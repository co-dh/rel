import Rel.Lang.TestRelIO
import Rel.Lang.TestSchemaDisk

/-! The `main` of `TestRelIO`'s program, ported from `TestIO.tradesIO`: `trades.csv` read, `big` and `pxOf`
    applied to it (`prog.c.run`), the results written; plain Lean, outside the `rel_module`. -/

namespace Rel.Lang.TestRelIO

/-- the CSV's columns: `sym` a symbol, `px` and `qty` numbers -/
abbrev trade : Schema := [("sym", S), ("px", N), ("qty", N)]
abbrev bigCols : Schema := [("sym", S), ("px", N)]

/-- `d/trades.csv` read, `big` written to `d/big`, `pxOf` keyed by symbol to `d/pxof` -/
def main (d : String) : IO Unit := do
  let cols : Db.CsvCols := [("sym", .atom, .sym, []), ("px", .atom, .i64, []), ("qty", .atom, .i64, [])]
  let (t, D) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] trade cols (d ++ "/trades.csv")
  let b ← prog.bigS.run t
  let p ← prog.pxOfS.run t
  Table.writeOwn D [] bigCols (d ++ "/big") (Table.write bigCols (d ++ "/big") b.val)
  Table.writeOwn D [("key", S)] [("val", N)] (d ++ "/pxof") (Table.writeKeyed [("key", S)] [("val", N)] (d ++ "/pxof") p)

-- by hand: qty 500 and 101 pass, rows (A,10) and (C,30) of three, A = 0 and C = 2 by first appearance; `big`
-- renumbered 0, 1; `pxOf` keyed by symbol
-- (the old `tradesIO` pin's values; the dictionary `sym.*` is written beside the tables)
/--
info: ([(0, 0, 10), (1, 2, 30)], [(0, 10), (2, 30)],
  ["big/.d.e", "big/.d.hi", "big/.d.lo", "big/px", "big/sym", "pxof/key/.d.e", "pxof/key/.d.hi", "pxof/key/.d.lo",
    "pxof/key/key", "pxof/val/.d.e", "pxof/val/.d.hi", "pxof/val/.d.lo", "pxof/val/val", "sym.e", "sym.hi", "sym.lo",
    "sym.rank", "trades.csv"])
-/
#guard_msgs in
#eval show IO _ from do
  let d := "/data/tmp/rel-test-io-main"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  IO.FS.writeFile (d ++ "/trades.csv") "sym,px,qty\nA,10,500\nB,20,50\nC,30,101\n"
  main d
  let big ← Table.read bigCols (d ++ "/big")
  let pxOf ← Table.readKeyed [("key", S)] [("val", N)] (d ++ "/pxof")
  let files := (← TestSchemaDisk.tree d).map (·.1)
  IO.FS.removeDirAll d
  return (big.toList, pxOf.toList, files)

end Rel.Lang.TestRelIO
