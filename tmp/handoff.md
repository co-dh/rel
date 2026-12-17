# BYSYM-3 handoff

Done (commit on worktree-agent-a46fd78b2b051aec3):
- Tab.sum at a product (List.lean), sum_holds (RepSums) and sum_wf (RepWF) product arms, proved.
- cc4371f elaborator part restored (Prim.pointwise, Use.row, St.row, OTy.factors).
- Tm.map? pair-of-maps arm (TmGen) + Tm.map?_spec pair case (GenSound): without it bysym ran as joins (2.5 s).
- Tick bysym = one sumBy over <price*size, size>.
- Pins updated: TestFusedM, Test/Kern45 (object check now at the call), Bench.Chess (m.den timeout at simp).
- Gates axioms pointfree listban noreduce exit 0; crate syms ok; Tick out/ diff -r vs master: identical, 8 queries.

Measured (1T hot, min of 6): bysym 16 ms (master 21 ms, q 26 ms); last/distinct/join unchanged.
Left: Step 2 (price*size inside groupFold) needs a new kscan Op or kernel: stopped, arithMap ~48% of compute.
