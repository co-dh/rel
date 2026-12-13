import Bench.Tick

/-! REL-TICK-BENCH's driver: with `TICK_Q` set, runs that query's `io` `TICK_REPS` times (1 by default) and prints
    each wall time; with it unset (`lake build`, `make bench`) it does nothing. `bench/tick/run.sh` runs it. -/

namespace Bench.Tick

def ioOf : String → Option (IO Unit)
  | "load" => some tickLoad.io | "proj" => some tickProj.io | "where" => some tickWhere.io
  | "notional" => some tickNotional.io | "last" => some tickLast.io | "bysym" => some tickSums.io
  | "distinct" => some tickDistinct.io | "join" => some tickJoin.io | "check" => some tickCheck.io | _ => none

def run : IO Unit := do
  let some q ← IO.getEnv "TICK_Q" | pure ()
  let some act := ioOf q
    | throw (IO.userError s!"TICK_Q={q}: no such query; one of load proj where notional last bysym distinct join check")
  let r := (← IO.getEnv "TICK_REPS").getD "1"
  let some reps := r.toNat? | throw (IO.userError s!"TICK_REPS={r} is not a natural number")
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    act
    let t1 ← IO.monoNanosNow
    IO.println s!"TICK q={q} rep={i} ms={(t1 - t0) / 1000000}"

end Bench.Tick

#eval Bench.Tick.run
