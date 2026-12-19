module public import Rel.Lang.TestRelDisk public meta import Rel.Lang.TestRelDisk @[expose] public section

/-! The `main` of `TestRelDisk`'s program (`doc/rel-lean-subset.zh.typ` 其它语句): the inputs read from disk, the
    definitions applied to them (`prog.c.run`), the results written; plain Lean, outside the `rel_module`, whose
    declarations are Rel. -/

namespace Rel.Lang.TestRelDisk

/-- `trade`'s columns as `schema%` read them -/
def trade : Schema := [("id", i64), ("qty", i32), ("name", char.L)]

/-- the program run on disk: `trade` and `s.csv` read, `y` and `texts` applied to them, written under `old` -/
def main : IO Unit := do
  let d ← IO.ofExcept Table.Dict.empty
  let x ← Table.read trade "/data/tmp/rel-test-rel-disk/trade"
  let s ← Table.readCsvDict d [] [("val", S)] [("val", .atom, .sym, [])] "/data/tmp/rel-test-rel-disk/s.csv"
  let y ← prog.y.run x
  let t ← prog.texts.run s.1 (Table.dictRel s.2)
  Table.writeOwn s.2 [] trade "/data/tmp/rel-test-rel-disk/old/y" (Table.write trade "/data/tmp/rel-test-rel-disk/old/y" y.val)
  Table.writeCsv (some s.2) [] [("val", C.L)] [("val", .text, .char, [])] "/data/tmp/rel-test-rel-disk/old/t.csv" t

-- `y` is `x`: its table is written as the bytes `trade` was read from; the texts of the symbols `ibm aapl ibm`
/-- info: (true, "val\nibm\naapl\nibm\n") -/
#guard_msgs in
#eval show IO (Bool × String) from do
  TestSchemaDisk.ioFixture
  main
  let y ← TestSchemaDisk.tree "/data/tmp/rel-test-rel-disk/old/y"
  return (!y.isEmpty && y == (← TestSchemaDisk.tree "/data/tmp/rel-test-rel-disk/trade"),
    ← IO.FS.readFile "/data/tmp/rel-test-rel-disk/old/t.csv")

end Rel.Lang.TestRelDisk
