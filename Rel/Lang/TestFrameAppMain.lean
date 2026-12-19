module

public import Rel.Lang.TestFrameApp.Compile
public meta import Rel.Lang.TestFrameApp.Compile

@[expose] public section

/-! The `main` of `TestFrameApp`'s program (IO step I9), ported from the old `tradeApp.io`: the four CSV inputs read,
    the definitions applied to them (`prog.c.run`), every result written as CSV; plain Lean, outside the `rel_module`.
    And the old `tsvApp`, a program with no definition: `csv '\t'` is the CSV reader and writer at the separator 9. -/

namespace Rel.Lang.TestFrameApp

/-- `K`'s element names, in code order -/
def kNames : List String := ["A", "B", "C"]
def tradeS : Schema := [("sym", K), ("day", D), ("time", N), ("price", Pr), ("size", N)]
def tradeC : Db.CsvCols :=
  [("sym", .atom, .i64, kNames), ("day", .atom, .date, []), ("time", .atom, .i64, []), ("price", .atom, .f64, []),
    ("size", .atom, .i64, [])]
def quoteS : Schema := [("sym", K), ("time", N), ("bid", N)]
def quoteC : Db.CsvCols := [("sym", .atom, .i64, kNames), ("time", .atom, .i64, []), ("bid", .atom, .i64, [])]
def venueS : Schema := [("sym", K), ("venue", C.L)]
def venueC : Db.CsvCols := [("sym", .atom, .i64, kNames), ("venue", .text, .char, [])]
def markS : Schema := [("sym", K), ("px", .opt N)]
def markC : Db.CsvCols := [("sym", .atom, .i64, kNames), ("px", Table.nullShape N, .i64, [])]
def bidS : Schema := [("sym", K), ("time", N), ("price", Pr), ("bid", .opt N)]
def bidC : Db.CsvCols :=
  [("sym", .atom, .i64, kNames), ("time", .atom, .i64, []), ("price", .atom, .f64, []), ("bid", Table.nullShape N, .i64, [])]
def cumS : Schema := [("sym", K), ("cum", N)]
def cumC : Db.CsvCols := [("sym", .atom, .i64, kNames), ("cum", .atom, .i64, [])]
def tvS : Schema := [("sym", K), ("time", N), ("venue", C.L)]
def tvC : Db.CsvCols := [("sym", .atom, .i64, kNames), ("time", .atom, .i64, []), ("venue", .text, .char, [])]
def ljS : Schema := [("val", .prod Trade (.opt Quote))]
-- a factor's columns are prefixed by its schema's name; `Quote`'s nullable together
def ljC : Db.CsvCols := tradeC.map (fun (c, s) => ("Trade." ++ c, s)) ++
  [("Quote.sym", .null, .i64, kNames), ("Quote.time", .null, .i64, []), ("Quote.bid", .null, .i64, [])]
def unitK : Schema := [("key", Obj.one)]
def unitC : Db.CsvCols := [("key", .atom, .i64, ["∗"]), ("val", .atom, .i64, [])]

/-- the old `tradeApp.io`: the inputs read from `d`, each output written to `d` as CSV -/
def main (d : String) : IO Unit := do
  let E ← IO.ofExcept Table.Dict.empty
  let (trades, _) ← Table.readCsvDict E [] tradeS tradeC (d ++ "/trades.csv")
  let (quotes, _) ← Table.readCsvDict E [] quoteS quoteC (d ++ "/quotes.csv")
  let (venues, _) ← Table.readCsvDict E [] venueS venueC (d ++ "/venues.csv")
  let (marks, _) ← Table.readCsvDict E [] markS markC (d ++ "/marks.csv")
  let w (K S : Schema) (c : Db.CsvCols) (p : String) (t : Tab K.obj S.obj) := Table.writeCsv none K S c (d ++ "/" ++ p : String) t
  w [] tradeS tradeC "big.csv" (← prog.big.run trades)
  w [("key", K)] [("size", N), ("n", N)] (("key", .atom, .i64, kNames) :: [("size", .atom, .i64, []), ("n", .atom, .i64, [])])
    "bysym.csv" (← prog.bySym.run trades)
  w [] tradeS tradeC "top2.csv" (← prog.top2.run trades)
  w [] bidS bidC "withbid.csv" (← prog.withBid.run trades quotes)
  w [] cumS cumC "cumsize.csv" (← prog.cumSize.run trades)
  w unitK [("val", N)] unitC "unquoted.csv" (← prog.unquoted.run trades quotes)
  w [] tradeS tradeC "late.csv" (← prog.late.run trades)
  w [("key", D)] [("val", N)] [("key", .atom, .date, []), ("val", .atom, .i64, [])] "perday.csv" (← prog.perDay.run trades)
  w [] ljS ljC "lj.csv" (← prog.lj.run trades quotes)
  w [] tvS tvC "tradevenue.csv" (← prog.tradeVenue.run trades venues)
  w unitK [("val", N)] unitC "marknulls.csv" (← prog.markNulls.run marks)
  w [] markS markC "filled.csv" (← prog.filled.run marks)

-- the CSV texts of `tt`, `qq`, `mm`: a header of the schema's columns, then one row per position, symbols by name,
-- a date `yyyy.mm.dd`, a null the empty field; the venues, a text quoted where it holds `,` (C has none)
def tradesCsv := "sym,day,time,price,size\nA,2024.01.15,1,10.5,100\nB,2024.01.15,2,20.25,50\n\
  A,2024.01.15,3,11.5,200\nC,2024.01.16,3,7.75,300\nB,2024.01.16,5,21.5,150\nA,2024.01.17,5,12.5,50\n\
  C,2024.01.17,6,8.25,100\n"
def quotesCsv := "sym,time,bid\nA,0,9\nB,1,19\nA,3,10\nA,3,11\nB,4,20\nA,6,13\n"
def venuesCsv := "sym,venue\nA,NY\nB,\"LN, main\"\n"
def marksCsv := "sym,px\nA,\nB,5\nC,\nA,7\nB,\n"

-- each declared output's text, by hand from the checks above: a positional output its value columns only, rows
-- renumbered; a keyed one the key column `key` first, rows in key order
def expected : List (String × String) := [
  ("big", "sym,day,time,price,size\nA,2024.01.15,1,10.5,100\nA,2024.01.15,3,11.5,200\nC,2024.01.16,3,7.75,300\n\
    B,2024.01.16,5,21.5,150\nC,2024.01.17,6,8.25,100\n"),
  ("bySym", "key,size,n\nA,300,2\nB,150,1\nC,400,2\n"),
  ("top2", "sym,day,time,price,size\nB,2024.01.16,5,21.5,150\nB,2024.01.15,2,20.25,50\n"),
  ("withBid", "sym,time,price,bid\nA,1,10.5,9\nB,2,20.25,19\nA,3,11.5,11\nC,3,7.75,\nB,5,21.5,20\nA,5,12.5,11\n\
    C,6,8.25,\n"),
  ("cumSize", "sym,cum\nA,100\nB,50\nA,300\nC,300\nB,200\nA,350\nC,400\n"),
  ("unquoted", "key,val\n∗,2\n"),
  ("late", "sym,day,time,price,size\nC,2024.01.16,3,7.75,300\nB,2024.01.16,5,21.5,150\nA,2024.01.17,5,12.5,50\n\
    C,2024.01.17,6,8.25,100\n"),
  ("perDay", "key,val\n2024.01.15,350\n2024.01.16,450\n2024.01.17,150\n"),
  -- each trade's quotes of its sym in quote order (A: q0 q2 q3 q5, B: q1 q4); C's rows once, the three `Quote`
  -- fields empty; a factor's columns are prefixed by its schema's name
  ("lj", "Trade.sym,Trade.day,Trade.time,Trade.price,Trade.size,Quote.sym,Quote.time,Quote.bid\n\
    A,2024.01.15,1,10.5,100,A,0,9\nA,2024.01.15,1,10.5,100,A,3,10\nA,2024.01.15,1,10.5,100,A,3,11\n\
    A,2024.01.15,1,10.5,100,A,6,13\nB,2024.01.15,2,20.25,50,B,1,19\nB,2024.01.15,2,20.25,50,B,4,20\n\
    A,2024.01.15,3,11.5,200,A,0,9\nA,2024.01.15,3,11.5,200,A,3,10\nA,2024.01.15,3,11.5,200,A,3,11\n\
    A,2024.01.15,3,11.5,200,A,6,13\nC,2024.01.16,3,7.75,300,,,\nB,2024.01.16,5,21.5,150,B,1,19\n\
    B,2024.01.16,5,21.5,150,B,4,20\nA,2024.01.17,5,12.5,50,A,0,9\nA,2024.01.17,5,12.5,50,A,3,10\n\
    A,2024.01.17,5,12.5,50,A,3,11\nA,2024.01.17,5,12.5,50,A,6,13\nC,2024.01.17,6,8.25,100,,,\n"),
  ("tradeVenue", "sym,time,venue\nA,1,NY\nB,2,\"LN, main\"\nA,3,NY\nB,5,\"LN, main\"\nA,5,NY\n"),
  ("markNulls", "key,val\n∗,3\n"),
  ("filled", "sym,px\nA,\nB,5\nC,5\nA,7\nB,7\n")]

-- `main` run in a fresh directory holding the inputs; each output must be a CSV file with its expected text, so a
-- missing, unread or different file fails the build
#eval show IO Unit from do
  let d := "/data/tmp/rel-test-frame-app"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  for (p, t) in [("trades.csv", tradesCsv), ("quotes.csv", quotesCsv), ("venues.csv", venuesCsv),
      ("marks.csv", marksCsv)] do IO.FS.writeFile (d ++ "/" ++ p : String) t
  main d
  let files := ["big.csv", "bysym.csv", "top2.csv", "withbid.csv", "cumsize.csv", "unquoted.csv", "late.csv",
    "perday.csv", "lj.csv", "tradevenue.csv", "marknulls.csv", "filled.csv"]
  for (p, (x, e)) in files.zip expected do
    let t ← IO.FS.readFile (d ++ "/" ++ p : String)
    unless t == e do throw (IO.userError s!"output `{x}` wrote {d}/{p}:\n{t}expected:\n{e}")
  IO.FS.removeDirAll d

/-- the old `tsvApp`: `rows : N ⟶ {a : [C], b : [C]}` read from `rows.tsv` and written back to `rows.out.tsv` -/
def tsvMain (d : String) : IO Unit := do
  let S : Schema := [("a", C.L), ("b", C.L)]
  let c : Db.CsvCols := [("a", .text, .char, []), ("b", .text, .char, [])]
  let (t, _) ← Table.readCsvDict (← IO.ofExcept Table.Dict.empty) [] S c (d ++ "/rows.tsv") 9
  Table.writeCsv none [] S c (d ++ "/rows.out.tsv") t 9

-- a `,` inside a TSV field is data, left unquoted; a `\t` inside one is quoted; the file written is the file read
#eval show IO Unit from do
  let d := "/data/tmp/rel-test-tsv-app"
  if ← System.FilePath.pathExists d then IO.FS.removeDirAll d
  IO.FS.createDirAll d
  let f := "a\tb\n1,2\t\"x\ty\"\n3\tz\n"
  IO.FS.writeFile (d ++ "/rows.tsv") f
  tsvMain d
  let t ← IO.FS.readFile (d ++ "/rows.out.tsv")
  unless t == f do throw (IO.userError s!"tsvMain wrote {d}/rows.out.tsv:\n{t}expected:\n{f}")
  IO.FS.removeDirAll d

end Rel.Lang.TestFrameApp
