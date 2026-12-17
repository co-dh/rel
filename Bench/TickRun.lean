import Bench.Tick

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

def ioOf : String → Option (IO Unit)
  | "load" => some do
      let d ← IO.ofExcept Table.Dict.empty
      let c ← Table.readCsvDict d [] tickS (cols tickS) "tick.csv"
      let r ← Table.readCsvDict d [] refS (cols refS) "ref.csv"
      Table.write tickS "tick" c.1.val
      Table.write refS "ref" r.1.val
  | "proj" => some do Table.write spS "out/proj" (← prog.proj.run (← tick)).val
  | "where" => some do Table.write tickS "out/where" (← prog.wh.run (← tick)).val
  | "notional" => some do Table.write nS "out/notional" (← prog.notional.run (← tick)).val
  | "last" => some do Table.writeCsv none [] spS (cols spS) "out/last.csv" (← prog.lastPx.run (← tick))
  | "bysym" => some do Table.writeCsv none [] sumsS (cols sumsS) "out/sums.csv" (← prog.bySym.run (← tick))
  | "distinct" => some do Table.writeCsv none [] nS (cols nS) "out/distinct.csv" (← prog.dist.run (← tick))
  | "join" => some do Table.write psS "out/join" (← prog.joined.run (← tick) (← ref)).val
  | "take5" => some do Table.writeCsv none [] spS (cols spS) "out/take5.csv" (← prog.take5.run (← tick))
  | "rtake5" => some do Table.writeCsv none [] spS (cols spS) "out/rtake5.csv" (← prog.rtake5.run (← tick))
  | "check" => some do
      let t ← tick
      Table.writeCsv none [] chkS (cols chkS) "out/proj.chk.csv" (← prog.cProj.run t)
      Table.writeCsv none [] chkS (cols chkS) "out/where.chk.csv" (← prog.cWhere.run t)
      Table.writeCsv none [] chkS (cols chkS) "out/notional.chk.csv" (← prog.cNotional.run t)
      Table.writeCsv none [] chkS (cols chkS) "out/join.chk.csv" (← prog.cJoin.run t (← ref))
  | _ => none

def run : IO Unit := do
  let some q ← IO.getEnv "TICK_Q" | pure ()
  let some act := ioOf q
    | throw (IO.userError s!"TICK_Q={q}: no such query; one of load proj where notional last bysym distinct join take5 rtake5 check")
  let r := (← IO.getEnv "TICK_REPS").getD "1"
  let some reps := r.toNat? | throw (IO.userError s!"TICK_REPS={r} is not a natural number")
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    act
    let t1 ← IO.monoNanosNow
    IO.println s!"TICK q={q} rep={i} ms={(t1 - t0) / 1000000}"

end Bench.Tick

#eval Bench.Tick.run
