import Rel.Lang.TestRelDisk

/-! The `main` of `TestRelDisk`'s program (`doc/rel-lean-subset.zh.typ` 其它语句): the inputs read from disk, the
    definitions applied to them (`prog.c.run`), the results written; plain Lean, outside the `rel_module`, whose
    declarations are Rel. -/

namespace Rel.Lang.TestRelDisk

/-- `trade`'s columns as `schema%` read them -/
def trade : Schema := [("id", i64), ("qty", i32), ("name", char.L)]

/-- the program run on disk: `trade` and `s.csv` read, `y` and `texts` applied to them, written where
    `TestSchemaDisk.tradesIO` writes -/
def main : IO Unit := do
  let d ← IO.ofExcept Table.Dict.empty
  let x ← Table.readOwn d "/data/tmp/rel-test-rel-disk/trade" (Table.read trade "/data/tmp/rel-test-rel-disk/trade")
  let s ← Table.readCsvDict d [] [("val", S)] [("val", .atom, .sym, [])] "/data/tmp/rel-test-rel-disk/s.csv"
  let y ← prog.y.run x
  let t ← prog.texts.run s.1 (Table.dictRel s.2)
  Table.writeOwn s.2 [] trade "/data/tmp/rel-test-rel-disk/old/y" (Table.write trade "/data/tmp/rel-test-rel-disk/old/y" y.val)
  Table.writeCsv (some s.2) [] [("val", C.L)] [("val", .text, .char, [])] "/data/tmp/rel-test-rel-disk/old/t.csv" t

-- both write the same bytes: the table `y` and the texts of the symbols
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  TestSchemaDisk.ioFixture
  let d := "/data/tmp/rel-test-rel-disk/old"
  TestSchemaDisk.tradesIO.io
  let a ← TestSchemaDisk.tree d
  IO.FS.removeDirAll d
  main
  return !a.isEmpty && a == (← TestSchemaDisk.tree d)

end Rel.Lang.TestRelDisk
