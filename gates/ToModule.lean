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

/-- `--meta <file> <module>...`: adds `public meta import <module>` after the last import of a file that is already a
    `module`, where an `#eval`/`#guard`/`decide` runs the code of that module (Lean names the module in its
    `Invalid meta definition` error). Modules the file already meta-imports are skipped. -/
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

def main (args : List String) : IO UInt32 := do
  match args with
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
  | "--meta" :: path :: mods => discard <| addMeta path (mods.map String.toName); return 0
  | _ =>
    let mut n := 0
    for p in args do
      if ← convert p then n := n + 1
    IO.println s!"converted {n} of {args.length}"
    return 0
