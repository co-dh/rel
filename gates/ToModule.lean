import Lean
open Lean Parser

/-!
`lean --run gates/ToModule.lean <file>...`: turns each file into a `module` whose imports are `public import`, followed
by `@[expose] public section`, so a proof edit stays out of the public .olean and its importers are replayed, not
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
  let some ims := imports? hdr | return false
  -- first import to last (the whole header when it has imports), else the very start of the file
  let lo := (hdr[2].getPos?).getD (.mk 0)
  let hi := (hdr.getTailPos?).getD (.mk 0)
  let body := ims.foldl (init := "") fun s (m, a) => s ++ s!"public import {if a then "all " else ""}{m}\n"
  let new := String.Pos.Raw.extract text (.mk 0) (if ims.isEmpty then .mk 0 else lo) ++ "module\n\n" ++ body ++ "\n@[expose] public section" ++
    (if ims.isEmpty then "\n\n" ++ text else String.Pos.Raw.extract text hi text.rawEndPos)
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
  let ins := new.foldl (init := "") fun s m => s ++ s!"\npublic meta import {m}"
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

/-- The declarations of a command (a `declaration` or an `initialize`, both led by `declModifiers`): itself, the body of an `open … in`/`set_option … in`, or a `mutual` block's. -/
partial def decls (c : Syntax) : Array Syntax :=
  match c.getKind with
  | `Lean.Parser.Command.declaration | `Lean.Parser.Command.initialize => #[c]
  | `Lean.Parser.Command.in => decls c[2]
  | `Lean.Parser.Command.mutual => c[1].getArgs.flatMap decls
  | _ => #[]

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

/-- `--meta-closure <file>...` (after the file's imports are built): elaborates each converted file and adds `meta` to
    every declaration of the file that a `meta` declaration of it uses, transitively, as Lean requires of compile-time
    code (an `elab`'s generated elaborator using a helper above it). Only files whose commands hold an `elab`,
    `elab_rules` or a `meta` declaration are elaborated. -/
def metaClosure (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path
  let (hdr, s, msgs) ← parseHeader ictx
  let m ← moduleNameOfFileName path (some (← IO.currentDir))
  let (env, msgs) ← Elab.processHeader hdr {} msgs ictx (mainModule := m)
  let cmds := commands ictx env s #[]
  let ds := cmds.flatMap decls
  unless cmds.any (fun c => c.getKind matches `Lean.Parser.Command.elab | `Lean.Parser.Command.elab_rules) ||
      ds.any (·[0][4][0].getKind == `Lean.Parser.Command.meta) do return false
  let st ← Elab.IO.processCommands ictx s (Elab.Command.mkState env msgs ((Options.empty).setBool `Elab.async false))
  let errs := st.commandState.messages.toArray.filter (·.severity == .error)
  -- the errors are the ones this pass removes (a meta declaration using a non-meta one); the build afterwards
  -- reports any it does not
  unless errs.isEmpty do IO.eprintln s!"{path}: {errs.size} errors before the meta closure"
  let env := st.commandState.env
  let own (c : Name) := env.getModuleIdxFor? c |>.isNone
  let mut todo := env.constants.map₂.toList.filterMap fun (n, _) => if isMarkedMeta env n then some n else none
  let mut seen : NameSet := {}
  let mut need : Array Name := #[]
  while h : todo ≠ [] do
    let c := todo.head h; todo := todo.tail
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    unless isMarkedMeta env c do need := need.push c
    todo := (ci.value?.map (·.getUsedConstants) |>.getD #[]).toList.filter own ++ todo
  let mut at_ : Array String.Pos.Raw := #[]
  for c in need do
    -- a name with no range of its own (`match_1`, `_proof_1`) is compiled with the declaration it belongs to
    let some r := declRangeExt.find? env c | continue
    let pos := ictx.fileMap.ofPosition r.selectionRange.pos
    -- the name: a declaration's `declId`, an `initialize`'s optional `x : T ←`
    let some d := ds.find? fun d => (if d.getKind == `Lean.Parser.Command.initialize then d[2][0] else d[1][1]).getPos? == some pos
      | throw <| .userError s!"{path}: no declaration command names {c} at {r.selectionRange.pos}"
    if let some p ← metaPos path d then at_ := at_.push p
  insertMeta path text at_.toList.eraseDups.toArray

/-- Every `@file` argument is replaced by the lines of that file (a list too long for one command line). -/
def expand (args : List String) : IO (List String) :=
  args.flatMapM fun a => if a.startsWith "@" then return ((← IO.FS.readFile (a.drop 1).toString).splitOn "\n").filter (· ≠ "")
    else return [a]

/-- `--plan <file>... -- <module>...`: the files after `--` name the modules with a command that evaluates code at
    elaboration (`#eval`, `#guard`, `#guard_msgs`, `run_cmd`, `decide`; read off the index's syntax tree). Such a
    module reads bodies the module system hides from a `module` importer (core's `Array.range` has no `@[expose]`,
    so `decide +kernel` sticks there) and code it would need as `meta`; a plain file sees all of them. So every such
    file that no `module` imports (`P`: the evaluators outside the import closure of the non-evaluators) stays plain;
    every other file becomes a `module`, and an evaluator among them meta-imports its imports. Prints `P`. -/
def plan (files : List String) (evals : NameSet) : IO Unit := do
  let mut imps : Std.HashMap Name (Array Name) := {}
  let mut path : Std.HashMap Name String := {}
  for p in files do
    let m ← moduleNameOfFileName p (some (← IO.currentDir))
    let (hdr, _, _) ← parseHeader (mkInputContext (← IO.FS.readFile p) p)
    imps := imps.insert m (hdr.raw[2].getArgs.map (·[4].getId)); path := path.insert m p
  for e in evals do
    unless path.contains e do throw <| .userError s!"--plan: evaluating module {e} is not among the files"
  -- the closure of the non-evaluators under imports: these must be modules or be imported only by plain files
  let mut keep : NameSet := {}
  let mut todo := imps.keys.filter (!evals.contains ·)
  while h : todo ≠ [] do
    let m := todo.head h; todo := todo.tail
    if keep.contains m || !path.contains m then continue
    keep := keep.insert m; todo := (imps.getD m #[]).toList ++ todo
  let plain := evals.toList.filter (!keep.contains ·)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let mut n := 0
  for (m, p) in path.toList do
    if plain.contains m then continue
    -- a file that already is a module keeps the imports and modifiers its author wrote
    unless ← convert p do continue
    n := n + 1
    if evals.contains m then discard <| addMeta p (imps.getD m #[]).toList
    discard <| addMetaKw env p
  IO.println s!"converted {n}; plain {plain.length}: {" ".intercalate (plain.map toString)}"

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
  | "--plan" :: rest =>
    let (fs, ms) := rest.span (· ≠ "--")
    plan fs (ms.drop 1 |>.foldl (fun s m => s.insert m.toName) {}); return 0
  | "--imports" :: paths =>
    -- `<file> <module>...` per file: the import graph, for the modules no other module imports (their public part is empty)
    for p in paths do
      let (hdr, _, _) ← parseHeader (mkInputContext (← IO.FS.readFile p) p)
      IO.println s!"{p} {" ".intercalate (hdr.raw[2].getArgs.toList.map (·[4].getId.toString))}"
    return 0
  | "--meta-all" :: path :: _ =>
    -- every import also as a `public meta import`: a file whose own commands run elaboration-time code from them
    let (hdr, _, _) ← parseHeader (mkInputContext (← IO.FS.readFile path) path)
    discard <| addMeta path (hdr.raw[2].getArgs.toList.map (·[4].getId)); return 0
  | files =>
    let mut n := 0
    for p in files do
      if ← convert p then n := n + 1
    IO.println s!"converted {n} of {files.length}"
    return 0
