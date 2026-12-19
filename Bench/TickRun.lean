module public import Bench.Tick public meta import Bench.Tick @[expose] public section

/-! REL-TICK-BENCH's driver, the `main` of `Bench/Tick.lean` (plain Lean, outside its `rel_module`): with `TICK_Q`
    set, runs that query `TICK_REPS` times (1 by default) — the tables read, the definition applied (`prog.X.run`), the
    answer written — and prints each wall time; with it unset (`lake build`, `make bench`) it does nothing.
    `bench/tick/run.sh` runs it in the data directory (`/data/tmp/rel-tick-bench/<size>`); paths are relative. -/

namespace Bench.Tick

open Rel Rel.Lang

def L64 : Obj := .atom .i64
def tickS : Schema := [("time", L64), ("sym", L64), ("price", L64), ("size", L64)]
def refS : Schema := [("sym", L64), ("sector", L64)]
def spS : Schema := [("sym", L64), ("price", L64)]
def psS : Schema := [("price", L64), ("sector", L64)]
def sumsS : Schema := [("sym", L64), ("notional", L64), ("size", L64)]
/-- a one-column answer, its column `val` as the old harness wrote it -/
def nS : Schema := [("val", L64)]
def chkS : Schema := [("rows", L64), ("total", L64)]
/-- every column a plain integer -/
def cols (S : Schema) : Db.CsvCols := S.map fun (n, _) => (n, .atom, .i64, [])

def tick : IO (Tab .long tickS.obj) := Table.read tickS "tick"
def ref : IO (Tab .long refS.obj) := Table.read refS "ref"

/-- Each query marks the end of its read and of its run (`mark`), so the driver prints compute apart from open and
    write: q's reference times the query on a table already in memory and writes nothing. -/
def ioOf (mark : String → IO Unit) : String → Option (IO Unit)
  | "load" => some do
      let d ← IO.ofExcept Table.Dict.empty
      let c ← Table.readCsvDict d [] tickS (cols tickS) "tick.csv"
      let r ← Table.readCsvDict d [] refS (cols refS) "ref.csv"
      Table.write tickS "tick" c.1.val
      Table.write refS "ref" r.1.val
  | "proj" => some do
      let t ← tick; mark "read"; let a ← prog.proj.run t; mark "run"; Table.write spS "out/proj" a.val
  | "where" => some do
      let t ← tick; mark "read"; let a ← prog.wh.run t; mark "run"; Table.write tickS "out/where" a.val
  | "notional" => some do
      let t ← tick; mark "read"; let a ← prog.notional.run t; mark "run"; Table.write nS "out/notional" a.val
  | "last" => some do
      let t ← tick; mark "read"; let a ← prog.lastPx.run t; mark "run"; Table.writeCsv none [] spS (cols spS) "out/last.csv" a
  | "bysym" => some do
      let t ← tick; mark "read"; let a ← prog.bySym.run t; mark "run"
      Table.writeCsv none [] sumsS (cols sumsS) "out/sums.csv" a
  | "distinct" => some do
      let t ← tick; mark "read"; let a ← prog.dist.run t; mark "run"; Table.writeCsv none [] nS (cols nS) "out/distinct.csv" a
  | "join" => some do
      let t ← tick; let r ← ref; mark "read"; let a ← prog.joined.run t r; mark "run"; Table.write psS "out/join" a.val
  | "take5" => some do
      let t ← tick; mark "read"; let a ← prog.take5.run t; mark "run"
      Table.writeCsv none [] spS (cols spS) "out/take5.csv" a
  | "rtake5" => some do
      let t ← tick; mark "read"; let a ← prog.rtake5.run t; mark "run"
      Table.writeCsv none [] spS (cols spS) "out/rtake5.csv" a
  -- q refs at 1e8, -s 10, /data/tmp/iasc9/iasc.q: iasc price 6051 ms, asc distinct sym 23, rank price 6396,
  -- dense rank (asc distinct p)?p 998, select from t where sym in exec sym from r 301 (IASC9).
  | "iasc" => some do
      let t ← tick; mark "read"; let a ← prog.gradePx.run t; mark "run"; Table.write nS "out/iasc" a.val
  | "ascsym" => some do
      let t ← tick; mark "read"; let a ← prog.ascSym.run t; mark "run"; Table.write nS "out/ascsym" a.val
  | "rank" => some do
      let t ← tick; mark "read"; let a ← prog.rankPx.run t; mark "run"; Table.write nS "out/rank" a.val
  | "semi" => some do
      let t ← tick; let r ← ref; mark "read"; let a ← prog.semi.run t r; mark "run"; Table.write tickS "out/semi" a.val
  | "check" => some do
      let t ← tick
      Table.writeCsv none [] chkS (cols chkS) "out/proj.chk.csv" (← prog.cProj.run t)
      Table.writeCsv none [] chkS (cols chkS) "out/where.chk.csv" (← prog.cWhere.run t)
      Table.writeCsv none [] chkS (cols chkS) "out/notional.chk.csv" (← prog.cNotional.run t)
      Table.writeCsv none [] chkS (cols chkS) "out/join.chk.csv" (← prog.cJoin.run t (← ref))
  | _ => none

def run : IO Unit := do
  let some q ← IO.getEnv "TICK_Q" | pure ()
  let marks ← IO.mkRef (#[] : Array (String × Nat))
  let some act := ioOf (fun s => do marks.modify (·.push (s, ← IO.monoNanosNow))) q
    | throw (IO.userError s!"TICK_Q={q}: no such query; one of load proj where notional last bysym distinct join take5 rtake5 iasc ascsym rank semi check")
  let r := (← IO.getEnv "TICK_REPS").getD "1"
  let some reps := r.toNat? | throw (IO.userError s!"TICK_REPS={r} is not a natural number")
  for i in [0:reps] do
    marks.set #[]
    let t0 ← IO.monoNanosNow
    act
    let t1 ← IO.monoNanosNow
    -- each phase in µs: from the previous mark (the start first) to its own; `write` from the last mark to the end
    let ms ← marks.get
    let (_, ph) := (ms.push ("write", t1)).foldl (fun (p, s) (n, t) => (t, s ++ s!" {n}_us={(t - p) / 1000}")) (t0, "")
    IO.println s!"TICK q={q} rep={i} ms={(t1 - t0) / 1000000}{ph}"

end Bench.Tick

#eval Bench.Tick.run