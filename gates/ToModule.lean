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

def main (args : List String) : IO UInt32 := do
  let mut n := 0
  for p in args do
    if ← convert p then n := n + 1
  IO.println s!"converted {n} of {args.length}"
  return 0
