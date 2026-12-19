import Lean
open Lean Parser

/-!
`lean --run gates/ToModule.lean [--plan] <file>... [-- <evaluating module>...]`, then `--meta-closure <file>` per converted
file once its imports are built, then `--plain` per module still failing: turns each file into a `module` whose imports are `public import`, followed by
`@[expose] public section`, so a proof edit stays out of the public .olean and its importers are replayed, not
rebuilt. The header is read by Lean's own parser (`parseHeader`), never by text matching: the edit replaces exactly the
span from the first import to the last, and every other byte of the file is kept.
-/

/-- The imports of a header as `(module, isAll)`; `none` if the header already is a `module` or has a `prelude`. -/
def imports? (hdr : Syntax) : Option (Array (Name × Bool)) := do
  guard hdr[0].isNone; guard hdr[1].isNone
  hdr[2].getArgs.mapM fun i => do
    -- Module.import = "public"? "meta"? "import" "all"? ident
    return (i[4].getId, !i[3].isNone)

def convert (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path
  let (hdr', _, msgs) ← parseHeader ictx
  let hdr := hdr'.raw
  if msgs.hasErrors then throw <| .userError s!"{path}: header does not parse: {← msgs.toList.mapM (·.toString)}"
  let some _ := imports? hdr | return false
  -- every line keeps its number, since a `#guard_msgs` text may quote one: `module` goes before the first import,
  -- `public` before each, the section after the last
  let ims := hdr[2].getArgs.filterMap (·.getPos?)
  let edits := match ims[0]?, hdr.getTailPos? with
    | some lo, some hi => (ims.map (·, "public ")).push (hi, " @[expose] public section") |>.push (lo, "module ")
    | _, _ => #[(.mk 0, "module @[expose] public section ")]
  -- from the last position back, so each edit leaves the earlier positions valid; at one position the later-pushed
  -- edit (`module`) lands first
  let new := (edits.reverse.qsort (·.1.byteIdx > ·.1.byteIdx)).foldl (init := text) fun t (p, s) =>
    String.Pos.Raw.extract t (.mk 0) p ++ s ++ String.Pos.Raw.extract t p t.rawEndPos
  IO.FS.writeFile path new
  return true

/-- Adds `public meta import <module>` after the last import of a file that is already a `module`, for an
    `#eval`/`#guard` that runs the code of that module. Modules the file already meta-imports are skipped. -/
def addMeta (path : String) (mods : List Name) : IO Bool := do
  let text ← IO.FS.readFile path
  let (hdr', _, msgs) ← parseHeader (mkInputContext text path)
  let hdr := hdr'.raw
  if msgs.hasErrors then throw <| .userError s!"{path}: header does not parse"
  let have_ := hdr[2].getArgs.filterMap fun i => if i[1].isNone then none else some i[4].getId
  let new := mods.eraseDups.filter (!have_.contains ·)
  if new.isEmpty then return false
  let some hi := hdr.getTailPos? | throw <| .userError s!"{path}: no imports"
  -- on the last import's line, so no line moves
  let ins := new.foldl (init := "") fun s m => s ++ s!" public meta import {m}"
  IO.FS.writeFile path (String.Pos.Raw.extract text (.mk 0) hi ++ ins ++ String.Pos.Raw.extract text hi text.rawEndPos)
  return true

/-- Lean accepts a `KeyedDeclsAttribute` (`term_elab`, `command_elab`, `macro`, `tactic`, `delab`, ...) in a module
    only on a `meta` declaration (`ensureAttrDeclIsMeta`, called from `KeyedDeclsAttribute.init`): the attribute's
    declaration has type `KeyedDeclsAttribute _`. -/
def keyed (env : Environment) (attr : Name) : IO Bool := do
  let some impl := (← attributeMapRef.get)[attr]? | return false
  return (env.find? impl.ref).any (·.type.getAppFn.constName? == some `Lean.KeyedDeclsAttribute)

/-- Every command of a file after its header, read by Lean's parser with `env`'s syntax (a command written in the
    file's own notation fails to parse and is skipped; a declaration starts a new command and parses). -/
partial def commands (ictx : InputContext) (env : Environment) (s : ModuleParserState) (acc : Array Syntax) :
    Array Syntax :=
  let (cmd, s', _) := parseCommand ictx { env, options := {} } s {}
  if isTerminalCommand cmd then acc else commands ictx env s' (acc.push cmd)

/-- The declarations of a command: a command led by `declModifiers` (`def`, `initialize`, `register_option`, …), the
    body of an `open … in`/`set_option … in`, or a `mutual` block's members. -/
partial def decls (c : Syntax) : Array Syntax :=
  match c.getKind with
  | `Lean.Parser.Command.in => decls c[2]
  | `Lean.Parser.Command.mutual => c[1].getArgs.flatMap decls
  | _ => if c[0].getKind == `Lean.Parser.Command.declModifiers then #[c] else #[]

/-- Where `meta` goes in a declaration's modifiers (before `unsafe`/`partial`, else before the keyword); `none` if
    it is `meta` already. -/
def metaPos (path : String) (c : Syntax) : IO (Option String.Pos.Raw) := do
  let mods := c[0]
  if mods[4][0].getKind == `Lean.Parser.Command.meta then return none
  unless mods[4].isNone do throw <| .userError s!"{path}: {c[1][1]} must be meta and is noncomputable"
  let some p := (if mods[5].isNone then if mods[6].isNone then c[1] else mods[6] else mods[5]).getPos?
    | throw <| .userError s!"{path}: declaration without a position"
  return some p

def insertMeta (path text : String) (at_ : Array String.Pos.Raw) : IO Bool := do
  if at_.isEmpty then return false
  IO.FS.writeFile path <| (at_.qsort (·.byteIdx > ·.byteIdx)).foldl (init := text) fun t p =>
    String.Pos.Raw.extract t (.mk 0) p ++ "meta " ++ String.Pos.Raw.extract t p t.rawEndPos
  return true

/-- Adds `meta` to each declaration of a `module` that carries a keyed attribute (`keyed`). -/
def addMetaKw (env : Environment) (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path
  let (_, s, _) ← parseHeader ictx
  let mut at_ : Array String.Pos.Raw := #[]
  for c in (commands ictx env s #[]).flatMap decls do
    let mods := c[0]
    let attrs := if mods[1].isNone then #[] else mods[1][0][1].getSepArgs
    let mut k := false
    for a in attrs do
      if a[1].getKind == `Lean.Parser.Attr.simple then k := k || (← keyed env a[1][0].getId)
    unless k do continue
    if let some p ← metaPos path c then at_ := at_.push p
  insertMeta path text at_

/-- `--meta-closure <file>` (after the file's imports are built): elaborates the file and closes `meta` over its
    definitions both ways, as Lean's phase check requires: what a meta definition uses (an `elab`'s or a `simproc`'s
    helper) and what uses a meta definition, own or imported; a module a meta definition reads from gets a
    `public meta import`. -/
def metaClosure (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path
  let (hdr, s, msgs) ← parseHeader ictx
  let m ← moduleNameOfFileName path (some (← IO.currentDir))
  let (env, msgs) ← Elab.processHeader hdr {} msgs ictx (mainModule := m)
  let cmds := commands ictx env s #[]
  let ds := cmds.flatMap decls
  let st ← Elab.IO.processCommands ictx s (Elab.Command.mkState env msgs (((Options.empty).setBool `Elab.async false).setBool `compiler.relaxedMetaCheck true))
  let errs := st.commandState.messages.toArray.filter (·.severity == .error)
  -- the errors are the ones this pass removes (a meta declaration using a non-meta one); the build afterwards
  -- reports any it does not
  unless errs.isEmpty do IO.eprintln s!"{path}: {errs.size} errors before the meta closure"
  let env := st.commandState.env
  let own (c : Name) := env.getModuleIdxFor? c |>.isNone
  let refs (c : Name) := (env.find? c |>.bind (·.value?) |>.map (·.getUsedConstants) |>.getD #[])
  -- the definitions: Lean checks the references of their code by phase (`Compiler/LCNF/Visibility.lean`); not
  -- `isNoncomputable`, which a definition the check refused now carries
  let code := env.constants.map₂.toList.filterMap fun (n, ci) =>
    if ci matches .defnInfo _ | .opaqueInfo _ then some n else none
  -- `meta` is closed both ways among them: what a meta declaration uses, and what uses a meta declaration
  let mut need : NameSet := code.foldl (fun s n => if isMarkedMeta env n then s.insert n else s) {}
  let mut grew := true
  while grew do
    grew := false
    for c in code do
      unless need.contains c do
        if (refs c).any (fun r => need.contains r || !own r && isMarkedMeta env r) || need.toList.any (refs · |>.contains c) then
          need := need.insert c; grew := true
  -- an imported declaration a meta one uses must come from a module imported `meta` (or from `Init`, which every
  -- module imports at both phases): `public meta import` its module, as the checker asks
  let deps : NameMap (Array Name) := env.header.moduleNames.zipWith (fun n d => (n, d.imports.map (·.module)))
    env.header.moduleData |>.foldl (fun m (n, is) => m.insert n is) {}
  let rec reach (todo : List Name) (s : NameSet) (fuel : Nat) : NameSet := match fuel, todo with
    | 0, _ | _, [] => s
    | f + 1, m :: ms => if s.contains m then reach ms s f else reach ((deps.getD m #[]).toList ++ ms) (s.insert m) f
  let metaMods := reach (`Init :: (env.header.imports.filter (·.isMeta)).toList.map (·.module)) {}
    (env.header.moduleNames.size * env.header.moduleNames.size + 1)
  let imps := need.toList.foldl (init := (∅ : NameSet)) fun s c => (refs c).foldl (init := s) fun s r =>
    match env.getModuleIdxFor? r with
    | some i => let n := env.header.moduleNames[i]!; if isMarkedMeta env r || metaMods.contains n then s else s.insert n
    | none => s
  let marks := need.toList.filter fun c => own c && !isMarkedMeta env c
  let ds := cmds.flatMap decls
  let mut at_ : Array String.Pos.Raw := #[]
  for c in marks do
    -- an internal name (`match_1`, `_unsafe_rec` of a `partial def`) is compiled with the declaration it belongs to:
    -- the longest proper prefix that is a constant, scopes kept (`initFn._sparseCasesOn_2._@.M._hyg.2`)
    let v := extractMacroScopes c
    let rec up (n : Name) (fuel : Nat) : Name :=
      let m := { v with name := n }.review
      if m != c && env.contains m then m else match fuel, n with
        | f + 1, .str p s => if (Name.mkSimple s).isInternalDetail then up p f else m
        | f + 1, .num p _ => up p f
        | _, _ => m
    let o := up v.name (v.name.getNumParts + 1)
    -- an internal name whose owner the environment lacks: the owner failed the very check this pass answers (an
    -- `elab_rules` elaborator); its references are in `need` already, and it has no text to mark
    if o.isInternalDetail && !env.contains o then
      IO.eprintln s!"{path}: {c}: owner {o} not in the environment; its references are marked"; continue
    let c := o
    if isMarkedMeta env c then continue
    let (r?, _) ← (findDeclarationRanges? c : CoreM _).toIO { fileName := path, fileMap := ictx.fileMap } { env }
    -- a declaration whose compilation failed keeps no range: found by its `declId`, the last components of its name
    let named (d : Syntax) := d[1][1][0].isIdent && d[1][1][0].getId.isSuffixOf (privateToUserName c)
    let pos := r?.map (ictx.fileMap.ofPosition ·.selectionRange.pos)
    -- the command whose text holds the name's position
    let holds (d : Syntax) := match pos, d.getPos?, d.getTailPos? with
      | some p, some a, some b => a ≤ p && p < b
      | none, _, _ => named d
      | _, _, _ => false
    let #[d] := ds.filter holds | throw <| .userError s!"{path}: no single declaration command names {c}"
    if let some p ← metaPos path d then at_ := at_.push p
  let marked ← insertMeta path text at_.toList.eraseDups.toArray
  return (← addMeta path imps.toList) || marked

/-- Every `@file` argument is replaced by the lines of that file (a list too long for one command line). -/
def expand (args : List String) : IO (List String) :=
  args.flatMapM fun a => if a.startsWith "@" then return ((← IO.FS.readFile (a.drop 1).toString).splitOn "\n").filter (· ≠ "")
    else return [a]

/-- Makes each `public section` of a file that already is a module `@[expose] public section`: its plain importers saw
    every definition's body, and the converted ones must still unfold them (a proof stays private either way). -/
def exposeSections (env : Environment) (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path
  let (_, s, _) ← parseHeader ictx
  -- Command.section = sectionHeader (attributes? "public"? "noncomputable"? "meta"?) "section" ident?
  let at_ := (commands ictx env s #[]).filterMap fun c =>
    if c.getKind == `Lean.Parser.Command.section && c[0][0].isNone && !c[0][1].isNone then c.getPos? else none
  if at_.isEmpty then return false
  IO.FS.writeFile path <| (at_.qsort (·.byteIdx > ·.byteIdx)).foldl (init := text) fun t p =>
    String.Pos.Raw.extract t (.mk 0) p ++ "@[expose] " ++ String.Pos.Raw.extract t p t.rawEndPos
  return true

/-- `--plan <file>... -- <module>...`: every file becomes a `module`; the files after `--` name the modules with a
    command that evaluates code at elaboration (`#eval`, `#guard`, `#guard_msgs`, `run_cmd`, `decide`; read off the
    index's syntax tree), and each meta-imports its imports, whose code it runs. Which files must stay plain is not
    decided here but by the elaborator, after the build (`--plain`). -/
def plan (files : List String) (evals : NameSet) : IO Unit := do
  let mut imps : Std.HashMap Name (Array Name) := {}
  let mut path : Std.HashMap Name String := {}
  let mut pre : NameSet := {}
  for p in files do
    let m ← moduleNameOfFileName p (some (← IO.currentDir))
    let (hdr, _, _) ← parseHeader (mkInputContext (← IO.FS.readFile p) p)
    imps := imps.insert m (hdr.raw[2].getArgs.map (·[4].getId)); path := path.insert m p
    if (imports? hdr.raw).isNone then pre := pre.insert m
  for e in evals do
    unless path.contains e do throw <| .userError s!"--plan: evaluating module {e} is not among the files"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let mut n := 0
  for (m, p) in path.toList do
    -- a file that already is a module keeps the imports and modifiers its author wrote
    unless ← convert p do continue
    n := n + 1
    if evals.contains m then discard <| addMeta p (imps.getD m #[]).toList
    discard <| addMetaKw env p
  -- a module imported by a converted file
  for m in pre do
    if path.toList.any fun (i, _) => !pre.contains i && (imps.getD i #[]).contains m then
      if ← exposeSections env (path.getD m "") then IO.println s!"exposed: {m}"
  IO.println s!"converted {n}"

/-- Turns a converted file back into a plain one by its header alone: `module`, and each import's `public` and `all`,
    go; a `meta import` of a module the file also imports plainly goes whole, any other loses `meta`. Every line keeps
    its number; `@[expose] public section` and `meta` declarations elaborate in a plain file as they are. -/
def unconvert (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let (hdr', _, msgs) ← parseHeader (mkInputContext text path)
  let hdr := hdr'.raw
  if msgs.hasErrors then throw <| .userError s!"{path}: header does not parse"
  let ims := hdr[2].getArgs
  let plainly := ims.filterMap fun i => if i[1].isNone then some i[4].getId else none
  -- a span to delete: a node's text, with one following blank so the words stay one apart
  let span (s : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
    let a ← s.getPos?; let b ← s.getTailPos?
    return (a, if String.Pos.Raw.get text b == ' ' then b + ' ' else b)
  let cuts := (#[hdr[0]].filterMap span) ++ ims.flatMap fun i =>
    if !i[1].isNone && plainly.contains i[4].getId then (span i).toArray
    else #[i[0], i[1], i[3]].filterMap span
  IO.FS.writeFile path <| (cuts.qsort (·.1.byteIdx > ·.1.byteIdx)).foldl (init := text) fun t (a, b) =>
    String.Pos.Raw.extract t (.mk 0) a ++ String.Pos.Raw.extract t b t.rawEndPos

/-- `--plain <file> -- <file>...` for a module whose build failed after `--meta-closure`: the file stays plain exactly
    when its plain form elaborates, i.e. the failure is the module system's (a body it hides from a module, as core's
    unexposed `Array.range` stops `decide +kernel`). Both forms elaborate as Lake runs `lean`, with the setup Lake
    wrote (its dynlibs carry the `@[extern]` kernels an `#eval` calls). Then the file and every file importing it (a
    module imports no plain file) turn plain (`unconvert`); each is printed with its reason, the module form's first
    error. -/
unsafe def plain (p : String) (files : List String) : IO UInt32 := do
  let m ← moduleNameOfFileName p (some (← IO.currentDir))
  let json := s!".lake/build/ir/{(p.dropEnd 5).toString}.setup.json"
  let setup ← ModuleSetup.load json
  let out ← IO.Process.output { cmd := "lean", args := #[p, "--setup", json] }
  if out.exitCode == 0 then throw <| .userError s!"--plain: {p} elaborates as a module"
  let err := (out.stdout.splitOn "\n").find? (·.contains "error") |>.getD out.stdout
  setup.dynlibs.forM Lean.loadDynlib
  let text ← IO.FS.readFile p
  let ictx := mkInputContext text p
  let (hdr, s, msgs) ← parseHeader ictx
  -- the plain form: the header's imports with no `public`, `meta` or `all`, outside the module system
  let ims := (Elab.HeaderSyntax.imports hdr).map ({ module := ·.module })
  let opts := ((Options.empty).setBool `Elab.async false).mergeBy (fun _ _ o => o) setup.options.toOptions
  let (env, msgs) ← Elab.processHeaderCore (Elab.HeaderSyntax.startPos hdr) ims false opts msgs ictx
    (plugins := setup.plugins) (mainModule := m) (package? := setup.package?)
  let st ← Elab.IO.processCommands ictx s (Elab.Command.mkState env msgs opts)
  let errs := st.commandState.messages.toArray.filter (·.severity == .error)
  unless errs.isEmpty do
    IO.eprintln s!"{p}: not a module-system failure, the plain form fails too:"
    for e in errs do IO.eprintln (← e.toString)
    return 1
  let mut imps : Std.HashMap Name (Array Name) := {}
  let mut path : Std.HashMap Name String := {}
  for f in files do
    let (h, _, _) ← parseHeader (mkInputContext (← IO.FS.readFile f) f)
    let n ← moduleNameOfFileName f (some (← IO.currentDir))
    imps := imps.insert n (h.raw[2].getArgs.map (·[4].getId)); path := path.insert n f
  let mut done : NameSet := {}
  let mut todo := [(m, err)]
  while h : todo ≠ [] do
    let (n, why) := todo.head h; todo := todo.tail
    if done.contains n then continue
    done := done.insert n
    unconvert (path.getD n p)
    IO.println s!"plain {n}: {why}"
    todo := todo ++ (imps.toList.filter (·.2.contains n)).map (·.1, s!"imports {n}")
  return 0

-- unsafe: `--meta-closure` enables the imports' initializers, as `lean` does before elaborating a file
unsafe def main (args : List String) : IO UInt32 := do
  match ← expand args with
  | ["--meta-closure", p] =>
    -- the file's imports run their `initialize`s (attributes, extensions) as `lean` would; one file per process,
    -- since a process imports once
    enableInitializersExecution
    initSearchPath (← findSysroot)
    if ← metaClosure p then IO.println s!"meta closure: {p}"
    return 0
  | "--plain" :: p :: "--" :: files =>
    enableInitializersExecution
    initSearchPath (← findSysroot)
    plain p files
  | "--plan" :: rest =>
    let (fs, ms) := rest.span (· ≠ "--")
    plan fs (ms.drop 1 |>.foldl (fun s m => s.insert m.toName) {}); return 0
  | "--imports" :: paths =>
    -- `<file> <module>...` per file: the import graph, for the modules no other module imports (their public part is empty)
    for p in paths do
      let (hdr, _, _) ← parseHeader (mkInputContext (← IO.FS.readFile p) p)
      IO.println s!"{p} {" ".intercalate (hdr.raw[2].getArgs.toList.map (·[4].getId.toString))}"
    return 0
  | files => plan files {}; return 0