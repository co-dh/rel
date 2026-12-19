import Lean
open Lean Parser

/-!
`lean --run gates/ToModule.lean [--plan] <file>... [-- <evaluating module>...]`, then `--min-imports <db> <gaps> <file>...` last (once
the plain set is settled, see below), then `--meta-closure <file>` per converted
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


/-! ### `--min-imports`: each file imports the modules whose declarations it uses -/

/-- One `import` of a header: its source span, module and qualifiers. -/
structure Imp where
  lo : String.Pos.Raw
  hi : String.Pos.Raw
  m : Name
  isPub : Bool
  isMeta : Bool
  isAll : Bool

/-- The header of a file read by `parseHeader`: whether it is a `module`, and its imports. -/
def readImps (path : String) : IO (Bool × Array Imp) := do
  let (hdr', _, msgs) ← parseHeader (mkInputContext (← IO.FS.readFile path) path)
  let hdr := hdr'.raw
  if msgs.hasErrors then throw <| .userError s!"{path}: header does not parse"
  let is ← hdr[2].getArgs.mapM fun i => do
    let some lo := i.getPos? | throw <| .userError s!"{path}: import without a position"
    let some hi := i.getTailPos? | throw <| .userError s!"{path}: import without a position"
    return { lo, hi, m := i[4].getId, isPub := !i[0].isNone, isMeta := !i[1].isNone, isAll := !i[3].isNone : Imp }
  return (!hdr[0].isNone, is)

/-- What the index says each module needs (its `module_need` view: the constants its declarations keep, the terms it
    elaborates and keeps nowhere, every source use, syntax kind, elaborator and attribute): the modules each module
    needs, and per namespace an `open` of it names, the modules declaring it, of which one suffices. -/
def indexNeeds (db : String) : IO (Std.HashMap Name NameSet × Std.HashMap Name (Std.HashMap Name NameSet)) := do
  let out ← IO.Process.output { cmd := "idx-sql", args := #["--db", db,
    "select distinct src, dst, coalesce(grp, '') as grp from module_need where src is not null and dst is not null"] }
  unless out.exitCode == 0 do throw <| .userError s!"idx-sql failed ({out.exitCode}): {out.stderr}"
  let rows ← IO.ofExcept <| (Json.parse out.stdout >>= (·.getArr?)).mapError (s!"idx-sql output is no JSON array: {·}")
  let mut uses : Std.HashMap Name NameSet := {}
  let mut opens : Std.HashMap Name (Std.HashMap Name NameSet) := {}
  for r in rows do
    let (u, d, g) ← IO.ofExcept <| (do return ((← r.getObjValAs? String "src").toName,
      (← r.getObjValAs? String "dst").toName, ← r.getObjValAs? String "grp")).mapError (s!"module_need row {r.compress}: {·}")
    if g.isEmpty then uses := uses.insert u ((uses.getD u {}).insert d)
    else
      let gs := opens.getD u {}
      opens := opens.insert u (gs.insert g.toName ((gs.getD g.toName {}).insert d))
  if uses.isEmpty then throw <| .userError "idx-sql returned no module_need rows"
  return (uses, opens)

/-- Edits applied from the last position back, so each leaves the earlier positions valid. -/
def applyEdits (text : String) (es : Array (String.Pos.Raw × String.Pos.Raw × String)) : String :=
  (es.qsort fun a b => a.1.byteIdx > b.1.byteIdx).foldl (init := text) fun t (lo, hi, s) =>
    String.Pos.Raw.extract t (.mk 0) lo ++ s ++ String.Pos.Raw.extract t hi t.rawEndPos

/-- `--min-imports <db> <gaps> <file>...`: rewrites every header to the project modules the file uses, reduced by
    transitive closure over the NEW graph (modules visited bottom-up), so an import another kept import already
    brings goes. Kept as written: qualifiers, an `import all`, every import of a module outside the files (the
    index has no graph for them; one a use needs and no kept import reaches is added), and a file with no use row
    at all (an aggregator that only re-exports). A new import of an evaluating file (one with `meta` imports) is
    also `meta`. `<gaps>`: lines `<module> <imported module>` the index does not show a use of but the build needs. -/
partial def minImports (db gapFile : String) (files : List String) : IO Unit := do
  let (uses, opens) ← indexNeeds db
  let gaps := (← IO.FS.readFile gapFile).splitOn "\n" |>.filterMap fun l =>
    match (l.splitOn "--")[0]!.trimAscii.toString.splitOn " " |>.filter (· ≠ "") with
    | [a, b] => some (a.toName, if b == "*" then .mkSimple b else b.toName, false) | [a, b, "meta"] => some (a.toName, b.toName, true) | _ => none
  let mut hdrs : Std.HashMap Name (String × Bool × Array Imp) := {}
  for p in files do
    let m ← moduleNameOfFileName p (some (← IO.currentDir))
    let (isMod, is) ← readImps p
    hdrs := hdrs.insert m (p, isMod, is)
  let ext := hdrs.fold (init := (∅ : NameSet)) fun s _ (_, _, is) => is.foldl (fun s i => if hdrs.contains i.m then s else s.insert i.m) s
  let ext := uses.fold (init := ext) fun s u ds => if hdrs.contains u then ds.toList.foldl (fun s d => if hdrs.contains d || d.getRoot == `Init then s else s.insert d) s else s
  initSearchPath (← findSysroot)
  -- a `decl_module` with no .olean (the index names a generated declaration's module wrongly): not an import, reported
  let mut found : NameSet := {}
  let mut bad : Array Name := #[]
  for n in ext.toList do
    match ← (findOLean n).toBaseIO with
    | .ok f => if ← f.pathExists then found := found.insert n else bad := bad.push n
    | .error _ => bad := bad.push n
  let ext := found
  for n in bad do IO.println s!"unresolved decl_module {n}: no .olean, its uses are ignored"
  let env ← importModules (ext.toArray.map ({ module := · })) {}
  let deps : Std.HashMap Name (Array Name) := (env.header.moduleNames.zip env.header.moduleData).foldl
    (fun m (n, d) => m.insert n (d.imports.map (·.module))) {}
  let rec closure (todo : List Name) (s : NameSet) (fuel : Nat) : NameSet := match fuel, todo with
    | 0, _ | _, [] => s
    | f + 1, m :: ms => if s.contains m then closure ms s f else closure ((deps.getD m #[]).toList ++ ms) (s.insert m) f
  let fuel := deps.size * deps.size + 1
  let reach : IO.Ref (Std.HashMap Name NameSet) ← IO.mkRef {}
  let extReach (m : Name) : IO NameSet := do
    if let some s := (← reach.get)[m]? then return s
    let s := closure [m] {} fuel
    reach.modify (·.insert m s); return s
  -- the closure over the OLD imports: a module added to a header from it closes no cycle
  let old : IO.Ref (Std.HashMap Name NameSet) ← IO.mkRef {}
  let rec oldReach (m : Name) (fuel : Nat) : IO NameSet := do
    if let some s := (← old.get)[m]? then return s
    let some (_, _, is) := hdrs[m]? | extReach m
    if fuel == 0 then throw <| .userError s!"import cycle at {m}"
    let mut s : NameSet := NameSet.empty.insert m
    for i in is do s := s.union (← oldReach i.m (fuel - 1))
    old.modify (·.insert m s); return s
  let edits : IO.Ref (Array (String × Array (String.Pos.Raw × String.Pos.Raw × String))) ← IO.mkRef #[]
  let log : IO.Ref (Array String) ← IO.mkRef #[]
  let rec visit (m : Name) (fuel : Nat) : IO Unit := do
    -- bounded by the number of modules, so an import cycle stops with its module
    if fuel == 0 then throw <| .userError s!"import cycle at {m}"
    if (← reach.get).contains m then return
    let some (p, isMod, is) := hdrs[m]? | return
    for i in is do if hdrs.contains i.m then visit i.m (fuel - 1)
    let reachOf (n : Name) : IO NameSet := do if hdrs.contains n then return (← reach.get).getD n {} else extReach n
    let some us := uses[m]? | do
      -- an aggregator: no use row, every import kept
      let mut s : NameSet := NameSet.empty.insert m
      for i in is do s := s.union (← reachOf i.m)
      reach.modify (·.insert m s); log.modify (·.push s!"keep {m}: no use row"); return
    let gm := gaps.filterMap fun (a, b, _) => if a == m then some b else none
    let mg := gaps.filterMap fun (a, b, k) => if a == m && k then some b else none
    -- gap `<module> *`: the build needs the whole old import closure (names read as strings, opened namespaces)
    let star := gm.any (· == .mkSimple "*")
    -- every module of the old closure: an import that shrinks would drop what the file reads through it
    let below ← oldReach m (hdrs.size + 1)
    let gm := if star then gm ++ below.toList else gm
    let need : NameSet := gm.foldl (fun s n => s.insert n) us
    let need := need.toList.foldl (init := (∅ : NameSet)) fun s n => if n.getRoot == `Init || n == m then s else s.insert n
    -- a module the index names without an .olean (`bad`) is no import
    let need := need.toList.foldl (init := (∅ : NameSet)) fun s n => if hdrs.contains n || found.contains n then s.insert n else s
    -- a use is of a module the old imports reach, since the file elaborated with them: a row naming another (a
    -- generated name such as `congr_simp` declared in several modules) is no need, and would close a cycle
    let need := need.toList.foldl (init := (∅ : NameSet)) fun s n => if below.contains n then s.insert n else s
    let pneed := need.toList.filter hdrs.contains
    -- a needed module that is no old import (reached through one) has no reach yet
    for n in pneed do visit n (fuel - 1)
    let mut red : NameSet := {}
    for n in pneed do
      let mut covered := false
      for k in pneed do
        if k != n && (← reachOf k).contains n then covered := true
      unless covered do red := red.insert n
    -- an `import all` of a project module, and every old import under a `*` gap, is kept as written
    for i in is do if (i.isAll || star) && hdrs.contains i.m then red := red.insert i.m
    let keepExt := is.filter fun i => !hdrs.contains i.m
    let mut cover : NameSet := NameSet.empty.insert m
    for n in red.toList do cover := cover.union (← reachOf n)
    for i in keepExt do cover := cover.union (← reachOf i.m)
    let mut newExt : Array Name := #[]
    -- `open N` needs one module declaring `N`: a group the cover misses gets the home with the smallest closure among
    -- those the old imports reach
    for (ns, hs) in (opens.getD m {}).toList do
      if hs.toList.any cover.contains then continue
      let cands ← (hs.toList.filter fun h => h != m && below.contains h && (hdrs.contains h || found.contains h)).mapM
        fun h => return (h, (← reachOf h).size)
      match cands.foldl (fun b c => if b.all (c.2 < ·.2) then some c else b) none with
      | some (h, _) =>
        if hdrs.contains h then red := red.insert h else newExt := newExt.push h
        cover := cover.union (← reachOf h)
      | none => log.modify (·.push s!"{m}: open {ns}: no module declaring it is below {m}")
    for n in need.toList.filter (!hdrs.contains ·) do
      unless cover.contains n do
        newExt := newExt.push n; cover := cover.union (← extReach n)
    reach.modify (·.insert m cover)
    let has (n : Name) := is.any (·.m == n)
    let evaluating := is.any (·.isMeta)
    -- a `meta` import of a module the file uses is not covered by a plain path: the code runs at elaboration
    let drops := is.filter fun i => hdrs.contains i.m && !red.contains i.m && !(i.isMeta && need.contains i.m)
    let adds := red.toList.filter (!has ·) ++ newExt.toList
    -- a gap marked `meta`: the code the file runs at elaboration needs the module at the meta phase
    let metaAdds := mg.filter fun n => !is.any (fun i => i.m == n && i.isMeta) && !(adds.contains n && evaluating)
    -- a needed module the old `meta` imports reached stays reachable at the meta phase (the code an `#eval` runs):
    -- through a kept `meta` import, a `meta` add, or one more `public meta import`, largest closure first
    let mut oldMeta : NameSet := {}
    for i in is do if i.isMeta then oldMeta := oldMeta.union (← oldReach i.m (hdrs.size + 1))
    let mut metaCover : NameSet := {}
    for i in is do if i.isMeta && !drops.any (·.lo == i.lo) then metaCover := metaCover.union (← reachOf i.m)
    for n in (if evaluating && isMod then adds else []) ++ metaAdds do metaCover := metaCover.union (← reachOf n)
    let mut metaAdds := metaAdds
    let ms ← (need.toList.filter oldMeta.contains).mapM fun n => return (n, (← reachOf n).size)
    for (n, _) in ms.toArray.qsort (·.2 > ·.2) do
      unless metaCover.contains n do
        metaAdds := metaAdds ++ [n]; metaCover := metaCover.union (← reachOf n)
    if drops.isEmpty && adds.isEmpty && metaAdds.isEmpty then return
    let some last := is.back? | throw <| .userError s!"{p}: no imports"
    let q := if isMod then "public " else ""
    let ins := adds.foldl (init := "") fun s n =>
      s ++ s!" {q}import {n}" ++ (if evaluating && isMod then s!" public meta import {n}" else "")
    let ins := ins ++ metaAdds.foldl (init := "") fun s n => s ++ s!" public meta import {n}"
    let es := (drops.map fun i => (i.lo, i.hi, "")) ++ (if ins.isEmpty then #[] else #[(last.hi, last.hi, ins)])
    edits.modify (·.push (p, es))
    log.modify (·.push s!"{m}: -{drops.toList.map (·.m)} +{adds}")
  for (m, _) in hdrs.toList do visit m (hdrs.size + 1)
  for (p, es) in ← edits.get do IO.FS.writeFile p (applyEdits (← IO.FS.readFile p) es)
  for l in ← log.get do IO.println l
  IO.println s!"min-imports: {(← edits.get).size} files changed"

/-- `--cone <file>...`: the sum over the modules of how many project modules each imports transitively (equal to the
    sum of the downstream cones: how many modules a public edit of one rebuilds, summed over every module). -/
def cone (files : List String) : IO Unit := do
  let mut hdrs : Std.HashMap Name (Array Name) := {}
  for p in files do
    let m ← moduleNameOfFileName p (some (← IO.currentDir))
    let (_, is) ← readImps p
    hdrs := hdrs.insert m (is.map (·.m))
  let hs := hdrs
  let rec go (todo : List Name) (s : NameSet) (fuel : Nat) : NameSet := match fuel, todo with
    | 0, _ | _, [] => s
    | f + 1, m :: ms => if s.contains m then go ms s f else go ((hs.getD m #[]).toList.filter hs.contains ++ ms) (s.insert m) f
  let mut total := 0
  for (m, _) in hs.toList do total := total + (go [m] {} (hs.size * hs.size + 1)).size - 1
  IO.println s!"modules {hs.size}, summed downstream cone {total}"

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
  | "--min-imports" :: db :: gaps :: files => minImports db gaps files; return 0
  | "--cone" :: files => cone files; return 0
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