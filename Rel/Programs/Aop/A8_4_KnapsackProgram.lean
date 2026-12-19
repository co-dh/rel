module


@[expose] public section

/-! # The knapsack program (`AOP/A8_4_KnapsackProgram.lean`), in Rel: no row ported here

The program is `Rel/Programs/Knapsack.lean`'s `kept` and `knap` on `Obj.long` items; companion's `knap_le` (the program
meets its specification) is `Rel.Programs.Aop.knapRefines` (`A8_4_Knapsack.lean`), premise-free on the program's data.
`run_knap` and `run_kept` are runs on one host input: a Rel run is a `check`, which takes no proof term (A10_2), so
each is a `#guard` of `Knapsack.lean` on instance `K.a` (the same four items, capacity 10). -/

-- not ported: run_knap (Freyd.Alg.RelSet.Knapsack.run_knap, 08-thinning.typ:750): a run is a check, not a theorem: `#guard prog.knap` (Knapsack.lean) at `K.a`, the one packing (6,5),(5,4)
-- not ported: run_kept (Freyd.Alg.RelSet.Knapsack.run_kept, 08-thinning.typ:754): a run is a check, not a theorem: `#guard prog.kept` (Knapsack.lean) at `K.a`, the same seven packings
