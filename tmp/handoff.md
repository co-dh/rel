# CALC-FIRST handoff

Done: orientation; scratch `Rel/ScratchCF.lean` printed the den-mode goals of piece rows (log /data/tmp/job/calcfirst.log).
Findings:
- In a listFix theorem row `up` is `Tm.call [] listFix.up … body`, body's `drop({(∗,1)})` is the `Tm.cutLit` form
  (`.arg (.call [1] prelude.drop …) (cast ⋯ lit)`), `at(0)` is `⟨𝟙, top(cast lit0)⟩ ≫ prim at` (not `Tm.at0`/`headAt`).
- `R×T` of parameters elaborates as `ran(⟨dom R, dom T⟩ top) ≫ ⟨π₁R, π₂T⟩`, so a general `pairProd` row does not match
  `catNat`'s product; plan: one row `catFork(X, Y, S) : ⟨X L(S), Y L(S)⟩ cat = ⟨X, Y⟩ cat L(S)`.
- `L(S) 𝟙` stays `.comp L(S) id` (no simplification).
Left: piece lemmas (Laws/ListFix.lean end): drop(1), drop(-1), take(-1) lax under L(S); at(i) lax generic in the index;
catFork; rows upLax/downLax calcs in Programs/ListFix; movesLax by lamLax in CylinderList; then the other rows.
