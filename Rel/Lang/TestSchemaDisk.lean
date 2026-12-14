import Rel.Run.Table
import Rel.Run.Lang.Embed
import Rel.Lang.GenSound
/-! `schema S from "dir"` (`doc/dataframe-design.zh.typ` F1): a table directory written with its `.d` (`Table.write`),
    its schema read back (`Table.readSchema`), and a program whose schema is read from it at elaboration. The
    directories are under `/data/tmp`. -/

namespace Rel.Lang.TestSchemaDisk

open Rel Rel.Lang.Table

def trade : Schema := [("id", .long), ("qty", .atom .i32), ("name", .arr (.atom .char))]

/-- `trade`'s three rows `(1, 0, a)`, `(2, 10, bc)`, `(3, 20, d)` written afresh to `d`. -/
def fixture (d : String) : IO Unit := do
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  let ⟨n, t⟩ := textCol ["a", "bc", "d"]
  write trade d ((Arr.ofFn .i64 n fun i => (i.val + 1).toUInt64, Arr.ofFn .i32 n fun i => (10 * i.val).toUInt64), t)

-- the schema read back is the one written: the names from `.d`, each object from its files
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  fixture "/data/tmp/rel-test-schema-disk/trade"; return (← readSchema "/data/tmp/rel-test-schema-disk/trade") == trade

/-! The program reads `T` from the directory: its columns at `i64`, `i32` and `[char]`, the objects named by their
    atoms, declared by the statement; `q` type-checks only at the object the file gives `qty`. -/

rel_program trades where
    schema T from "/data/tmp/rel-test-schema-disk/trade"
    obj P
    input x : P ⟶ T from "/data/tmp/rel-test-schema-disk/trade"
    q : P ⟶ i32 ≜ x col T "qty"
    test q = {(0,0),(1,10),(2,20)} where x ≜ {(0,((1,0),"a")),(1,((2,10),"bc")),(2,((3,20),"d"))}



-- a directory with no `.d` is refused where the program names it
/--
error: no such file or directory (error code: 2)
  file: /data/tmp/rel-test-schema-disk/none/.d.lo
-/
#guard_msgs in
rel_program noSchema where
    schema U from "/data/tmp/rel-test-schema-disk/none"
    obj P
    input x : P ⟶ U from "/data/tmp/rel-test-schema-disk/none"

/-! A declared table is read against its `.d` (`checkDisk`, by `readSide`): the error of a read of `d` as `S`, if any. -/

def readErr (S : Schema) (d : String) : IO String := do
  match ← (read S d).toBaseIO with | .ok _ => return "ok" | .error e => return s!"{e}"

/-- info: "ok" -/
#guard_msgs in
#eval do fixture "/data/tmp/rel-test-schema-disk/trade"; readErr trade "/data/tmp/rel-test-schema-disk/trade"

/-- info: "/data/tmp/rel-test-schema-disk/trade/.d: column qty is i32, declared i64" -/
#guard_msgs in
#eval readErr [("id", .long), ("qty", .long), ("name", .arr (.atom .char))] "/data/tmp/rel-test-schema-disk/trade"

/-- info: "/data/tmp/rel-test-schema-disk/trade/.d: column price is not on disk, declared f64" -/
#guard_msgs in
#eval readErr (trade ++ [("price", .atom .f64)]) "/data/tmp/rel-test-schema-disk/trade"

/-- info: "/data/tmp/rel-test-schema-disk/trade/.d: column name is [char] on disk, not declared" -/
#guard_msgs in
#eval readErr (trade.take 2) "/data/tmp/rel-test-schema-disk/trade"

-- a directory without `.d` (older data) is read as before: `.d` removed, the same declared schema reads
/-- info: "ok" -/
#guard_msgs in
#eval do
  IO.FS.removeFile "/data/tmp/rel-test-schema-disk/trade/.d.lo"
  readErr [("id", .long), ("qty", .atom .i32)] "/data/tmp/rel-test-schema-disk/trade"

-- a name with no files is `none` at once (it once recursed on `.1` for ever), whatever the name's form
/-- info: [true, true, true] -/
#guard_msgs in
#eval do
  fixture "/data/tmp/rel-test-schema-disk/trade"
  return [(← objOf? "/data/tmp/rel-test-schema-disk/trade" "nope").isNone, (← objOf? "/data/tmp/rel-test-schema-disk/trade" "").isNone,
    (← objOf? "/data/tmp/rel-test-schema-disk/trade" "id.1.2").isNone]

/-! A program of every data statement, written to `/data/tmp/rel-test-rel-disk`: `TestRelDisk` writes it again as Lean
    and checks that both write the same bytes. -/

/-- The table `trade` (`fixture`) and the csv `s.csv` of the symbols `ibm aapl ibm`, written afresh. -/
def ioFixture : IO Unit := do
  let d := "/data/tmp/rel-test-rel-disk"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  fixture (d ++ "/trade")
  IO.FS.writeFile (d ++ "/s.csv") "val\nibm\naapl\nibm\n"

#eval ioFixture

rel_program tradesIO where
    schema T from "/data/tmp/rel-test-rel-disk/trade"
    obj P
    obj S : sym
    obj C : char
    input x : P ⟶ T from "/data/tmp/rel-test-rel-disk/trade"
    input s : P ⟶ S from csv "/data/tmp/rel-test-rel-disk/s.csv"
    dictionary D : S ⟶ [C]
    y : P ⟶ T ≜ x
    texts : P ⟶ [C] ≜ s D
    output y to "/data/tmp/rel-test-rel-disk/old/y"
    output texts to csv "/data/tmp/rel-test-rel-disk/old/t.csv"

/-- The bytes of the files under `d`, by their path below `d`, in name order. -/
partial def tree (d : System.FilePath) : IO (List (String × List UInt8)) := do
  let es := (← d.readDir).qsort (·.fileName < ·.fileName)
  es.toList.flatMapM fun e => do
    if ← e.path.isDir then return (← tree e.path).map fun (p, b) => (e.fileName ++ "/" ++ p, b)
    else return [(e.fileName, (← IO.FS.readBinFile e.path).toList)]

end Rel.Lang.TestSchemaDisk
