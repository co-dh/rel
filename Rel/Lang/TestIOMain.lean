module public import Rel.Lang.TestRelIO
 public meta import Rel.Lang.TestRelIO  public import Rel.Lang.TestSchemaDiskText public meta import Rel.Lang.TestSchemaDiskText @[expose] public section

/-! The `main` of `TestRelIO`'s program, ported from `TestIO.tradesIO`: `trades.csv` read, `big` and `pxOf`
    applied to it (`prog.c.run`), the results written; plain Lean, outside the `rel_module`. -/

namespace Rel.Lang.TestRelIO

/-- the CSV's columns: `sym` a symbol, `px` and `qty` numbers -/
abbrev trade : Schema := [("sym", S), ("px", N), ("qty", N)]
abbrev bigCols : Schema := [("sym", S), ("px", N)]

/-- `d/trades.csv` read, `big` written to `d/big`, `pxOf` keyed by symbol to `d/pxof` -/
def tradeCols : Db.CsvCols := [("sym", .atom, .sym, []), ("px", .atom, .i64, []), ("qty", .atom, .i64, [])]
def bigCsv : Db.CsvCols := [("sym", .atom, .sym, []), ("px", .atom, .i64, [])]

def main (d : String) : IO Unit := do
  let (t, D) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] trade tradeCols (d ++ "/trades.csv")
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

/-! The old `TestIO` IO programs: each `input` a read in a `main`, each `output` a write, the definitions in between
    `TestRelIO`'s, run by `prog.c.run`; a program with no definition is its reads and writes alone. -/

abbrev symS : Schema := [("val", S)]
abbrev numS : Schema := [("val", N)]
abbrev keyS : Schema := [("key", S)]
abbrev textS : Schema := [("val", C.L)]
def symCols : Db.CsvCols := [("val", .atom, .sym, [])]
def numCols : Db.CsvCols := [("val", .atom, .i64, [])]
def kvCols : Db.CsvCols := [("key", .atom, .sym, []), ("val", .atom, .i64, [])]
def textCols : Db.CsvCols := [("val", .text, .char, [])]

/-- `m d` run in a fresh directory `d` holding the files `fs`; the texts of the files `rs` it wrote -/
def inDir (d : String) (fs : List (String × String)) (m : String → IO Unit) (rs : List String) : IO (List String) := do
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  for (p, t) in fs do IO.FS.writeFile (d ++ "/" ++ p : String) t
  m d
  let r ← rs.mapM fun p => IO.FS.readFile (d ++ "/" ++ p : String)
  IO.FS.removeDirAll d
  return r

/-- the CSV `p` of one symbol column, read into the dictionary `D` -/
def readSym (D : Table.Dict) (p : String) : IO (Tab N S × Table.Dict) := Table.readCsvDict D [] symS symCols p

-- the old `missingIO`: an input whose files are missing is refused before anything is written, the OS error naming
-- the file
/--
info: no such file or directory (error code: 2)
  file: /data/tmp/rel-test-io-none/t/val
-/
#guard_msgs in
#eval show IO Unit from do
  match ← (Table.read numS "/data/tmp/rel-test-io-none/t").toBaseIO with | .ok _ => IO.println "ok" | .error e => IO.println e

/-- the old `csvOutIO` then `csvBackIO`: `big` (its value columns) and `pxOf` (the key column `key` then `val`)
    written to CSV, read back under the same types and copied to the table directories `b` and `q` -/
def csvMain (d : String) : IO Unit := do
  let (t, D) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] trade tradeCols (d ++ "/trades.csv")
  Table.writeCsv (some D) [] bigCols bigCsv (d ++ "/big.csv") (← prog.bigS.run t)
  Table.writeCsv (some D) keyS numS kvCols (d ++ "/pxof.csv") (← prog.pxOfS.run t)
  let (b, D) ← Table.readCsvDict D [] bigCols bigCsv (d ++ "/big.csv")
  let (q, D) ← Table.readCsvDict D keyS numS kvCols (d ++ "/pxof.csv")
  Table.writeOwn D [] bigCols (d ++ "/b") (Table.write bigCols (d ++ "/b") b.val)
  Table.writeOwn D keyS numS (d ++ "/q") (Table.writeKeyed keyS numS (d ++ "/q") q)

-- by hand: qty 500 and 101 pass, rows (A,10) and (C,30); A = 0, C = 2; the texts as the writer gives them (a symbol
-- by its text, an integer in shortest decimal), the tables as read back
/--
info: ("sym,px\nA,10\nC,30\n", "key,val\nA,10\nC,30\n", [(0, 0, 10), (1, 2, 30)], [(0, 10), (2, 30)])
-/
#guard_msgs in
#eval show IO _ from do
  let d := "/data/tmp/rel-test-io-csv"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  IO.FS.writeFile (d ++ "/trades.csv") "sym,px,qty\nA,10,500\nB,20,50\nC,30,101\n"
  csvMain d
  let big ← IO.FS.readFile (d ++ "/big.csv")
  let pxOf ← IO.FS.readFile (d ++ "/pxof.csv")
  let b ← Table.read bigCols (d ++ "/b")
  let q ← Table.readKeyed keyS numS (d ++ "/q")
  IO.FS.removeDirAll d
  return (big, pxOf, b.toList, q.toList)

-- the old `csvNullIO`: `name : [C]` a text (the field's bytes, `"…"` quoted where they hold `,` `"` or a line end),
-- `px : 1+N` nullable (the empty field its null), read and written back unchanged. By hand: the rows ("abc", 10),
-- ("x,\"y\"", null), ("", 7)
/--
info: ("name,px\nabc,10\n\"x,\"\"y\"\"\",\n,7\n",
 [(0, [97, 98, 99], Sum.inr 10), (1, [120, 44, 34, 121, 34], Sum.inl ()), (2, [], Sum.inr 7)])
-/
#guard_msgs in
#eval show IO _ from do
  let d := "/data/tmp/rel-test-io-null"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  IO.FS.writeFile (d ++ "/in.csv") "name,px\nabc,10\n\"x,\"\"y\"\"\",\n,7\n"
  let S : Schema := [("name", .arr (.atom .char)), ("px", .opt .long)]
  let cols : Db.CsvCols := [("name", .text, .char, []), ("px", Table.nullShape .long, .i64, [])]
  let (t, _) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] S cols (d ++ "/in.csv")
  Table.writeCsv none [] S cols (d ++ "/out.csv") t
  let out ← IO.FS.readFile (d ++ "/out.csv")
  let (back, _) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] S cols (d ++ "/out.csv")
  IO.FS.removeDirAll d
  return (out, back.toList)

-- the old `csvRecNullIO` and `csvDateKeyIO`: `N×(1+Q)`, `Q = {sym : K, bid : N}`, the factor `N` one column, `1+Q`
-- one nullable column per field of `Q` labelled by its factor, both empty the `1`; a `date` key the column `key`
-- before `val`, written back in key order; a row with one field of `Q` empty and not the other refused, naming the
-- row and both columns
/--
info: ("N,Q.sym,Q.bid\n5,A,10\n6,,\n7,B,0\n",
 "key,val\n2024.01.15,1\n2024.01.16,3\n",
 [(0, 5, Sum.inr (0, 10)), (1, 6, Sum.inl ()), (2, 7, Sum.inr (1, 0))],
 [(19737, 1), (19738, 3)],
 "/data/tmp/rel-test-io-rec/bad.csv: data row 2: column 'Q.sym' is not empty and column 'Q.bid' is empty (null); the columns of one `1+S` are empty together, and all of them empty is the `1`")
-/
#guard_msgs in
#eval show IO _ from do
  let d := "/data/tmp/rel-test-io-rec"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  IO.FS.writeFile (d ++ "/in.csv") "N,Q.sym,Q.bid\n5,A,10\n6,,\n7,B,0\n"
  IO.FS.writeFile (d ++ "/days.csv") "key,val\n2024.01.16,3\n2024.01.15,1\n"
  let cols : Db.CsvCols := [("N", .atom, .i64, []), ("Q.sym", .null, .i64, ["A", "B"]), ("Q.bid", .null, .i64, [])]
  let S : Schema := [("val", .prod .long (.opt (.prod .long .long)))]
  let dK : Schema := [("key", .atom .date)]
  let dCols : Db.CsvCols := [("key", .atom, .date, []), ("val", .atom, .i64, [])]
  let (t, _) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] S cols (d ++ "/in.csv")
  Table.writeCsv none [] S cols (d ++ "/out.csv") t
  let (dt, _) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) dK numS dCols (d ++ "/days.csv")
  Table.writeCsv none dK numS dCols (d ++ "/days-out.csv") dt
  let out ← IO.FS.readFile (d ++ "/out.csv")
  let days ← IO.FS.readFile (d ++ "/days-out.csv")
  let (back, _) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] S cols (d ++ "/out.csv")
  let (dback, _) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) dK numS dCols (d ++ "/days-out.csv")
  IO.FS.writeFile (d ++ "/bad.csv") "N,Q.sym,Q.bid\n5,A,10\n6,A,\n"
  let bad ← try (do let _ ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] S cols (d ++ "/bad.csv"); pure "read") catch e => pure e.toString
  IO.FS.removeDirAll d
  return (out, days, back.toList, dback.toList, bad)

/-- the old `csvSymIO`: each CSV's texts interned into one dictionary, in read order, and every output decoded
    through it; so two files' equal texts are one id and `both`, `common` meet on ids -/
def symMain (d : String) : IO Unit := do
  let (a, D) ← readSym (← IO.ofExcept Table.Dict.empty) (d ++ "/a.csv")
  let (b, D) ← readSym D (d ++ "/b.csv")
  Table.writeCsv (some D) [] symS symCols (d ++ "/a-out.csv") a
  Table.writeCsv (some D) [] symS symCols (d ++ "/u.csv") (← prog.both.run a b)
  Table.writeCsv (some D) [] symS symCols (d ++ "/i.csv") (← prog.common.run a b)

-- by hand: `a` interns x, y as ids 0, 1; `b`'s x is id 0 again and its z the next id, 2. `a` written back is its
-- file; `both` = {(0,0),(1,1),(1,2)}, the pair (0,x) of the two files one row; `common` = {(0,0)}. Were `b` its own
-- dictionary (x 0, z 1), `both`'s (1,z) would read back as y
/-- info: ["val\nx\ny\n", "val\nx\ny\nz\n", "val\nx\n"] -/
#guard_msgs in
#eval inDir "/data/tmp/rel-test-io-sym" [("a.csv", "val\nx\ny\n"), ("b.csv", "val\nx\nz\n")] symMain
  ["a-out.csv", "u.csv", "i.csv"]

/-- the old `libAIO`/`libBIO`: the CSV `x` written as the own table `x` of the library `one`, the dictionary starting
    as `one`'s and the texts it adds appended there -/
def libIn (x d : String) : IO Unit := do
  let (t, D) ← readSym (← Table.libDict (d ++ "/one")) (d ++ "/" ++ x ++ ".csv")
  Table.writeOwn D [] symS (d ++ "/one/" ++ x) (Table.write symS (d ++ "/one/" ++ x) t.val)

/-- the old `libMeetIO`: `a` and `b` read as they lie in `one`, `c.csv` into `one`'s dictionary; `common`, `both`
    written into `one` -/
def libMeet (d : String) : IO Unit := do
  let a ← Table.read symS (d ++ "/one/a")
  let b ← Table.read symS (d ++ "/one/b")
  let (c, D) ← readSym (← Table.libDict (d ++ "/one")) (d ++ "/c.csv")
  let w (x : String) (t : Tab N S) := Table.writeOwn D [] symS (d ++ "/one/" ++ x) (Table.write symS (d ++ "/one/" ++ x) t.val)
  w "common" (← prog.common.run a b)
  w "both" (← prog.both.run a c)

-- by hand: `libIn "a"` writes `a` = ibm aapl into `one` (ids 0 1, the dictionary `ibm aapl`); `libIn "b"` writes `b` =
-- msft aapl, interned into that dictionary: msft takes id 2 and aapl keeps 1. `libMeet` reads both as they lie and
-- `c.csv` = zz ibm into `one`'s dictionary (zz 3, ibm 0): `common` = a ∩ b = {(1,1)}, renumbered (0,1); `both` =
-- a ∪ c = {(0,0),(0,3),(1,0),(1,1)}, renumbered; the dictionary after is `ibm aapl msft zz`
/--
info: (["ibm", "aapl", "msft", "zz"], [[(0, 0), (1, 1)], [(0, 2), (1, 1)], [(0, 1)], [(0, 0), (1, 3), (2, 0), (3, 1)]])
-/
#guard_msgs in
#eval show IO _ from do
  let d := "/data/tmp/rel-test-io-lib"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  IO.FS.writeFile (d ++ "/a.csv") "val\nibm\naapl\n"
  IO.FS.writeFile (d ++ "/b.csv") "val\nmsft\naapl\n"
  IO.FS.writeFile (d ++ "/c.csv") "val\nzz\nibm\n"
  libIn "a" d; libIn "b" d; libMeet d
  let D ← Table.libDict (d ++ "/one")
  let r ← ["a", "b", "common", "both"].mapM fun t => return (← Table.read symS (d ++ "/one/" ++ t)).toList
  IO.FS.removeDirAll d
  let ts : List String := D.toList.map fun (_, b) => String.ofList (b.map fun c => Char.ofNat c.toNat)
  return (ts, r)

/-- the old `unenumIO`, `symLtIO`, `symAscIO`: `a.csv` read, the dictionary passed as the relation `S ⟶ [C]`
    (`Table.dictRel`) to `texts`, `lts`, `rk`, `sorted` and `ns` -/
def dictMain (d : String) : IO Unit := do
  let (a, D) ← readSym (← IO.ofExcept Table.Dict.empty) (d ++ "/a.csv")
  let R := Table.dictRel D
  Table.writeCsv (some D) [] textS textCols (d ++ "/t.csv") (← prog.texts.run a R)
  Table.writeCsv (some D) [] numS numCols (d ++ "/l.csv") (← prog.lts.run a R)
  Table.writeCsv (some D) keyS numS kvCols (d ++ "/r.csv") (← prog.rk.run R)
  Table.writeCsv (some D) [] textS textCols (d ++ "/s.csv") (← prog.sorted.run a R)
  Table.writeCsv (some D) [] symS symCols (d ++ "/n.csv") (← prog.ns.run a R)

-- by hand: `ibm aapl ibm` interns as ids 0 1 0, so `texts` gives the file's own words
/-- info: ["val\nibm\naapl\nibm\n"] -/
#guard_msgs in
#eval inDir "/data/tmp/rel-test-io-unenum" [("a.csv", "val\nibm\naapl\nibm\n")] dictMain ["t.csv"]

-- by hand: `b a c` interns as ids 0 1 2, whose ranks are 1 0 2: `lts` on positions is (1,0) (1,2) (0,2), its values by
-- position 0 1 1 are 2 0 2 (a positional key is not written); `rk` is b↦1 a↦0 c↦2; `sorted` and `ns` give the texts
-- `a b c`, though the ids are in insertion order `b a c`
/--
info: ["val\n2\n0\n2\n", "key,val\nb,1\na,0\nc,2\n", "val\na\nb\nc\n", "val\na\nb\nc\n"]
-/
#guard_msgs in
#eval inDir "/data/tmp/rel-test-io-dict" [("a.csv", "val\nb\na\nc\n")] dictMain ["l.csv", "r.csv", "s.csv", "n.csv"]

end Rel.Lang.TestRelIO
