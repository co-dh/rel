# CYL-TR handoff (WIP)

Done:
- Rel/Programs/Cylinder.lean: new `trans`, `P`, `transLax` restated with `F(P(S))`, `estConcatP`, fusion calc
  through `F(P(est(R)))`, trans tests re-pinned.
- Rel/Lang/Laws/Cylinder.lean BUILDS GREEN: `listKey_inj`, mutual `Obj.key_inj`/`PF.shKey_inj` (every object),
  general `cpTm E X`/`cp_iff`/`cp_den` (no flat hypothesis; `cons713_den` lost `hE`), `colAt`, `colAt_lax`,
  `Tm.ixTm`(+`_den`), `Tm.transBody`, `Tm.transCall A k os os'`, `positionsL_true`, `Tm.transCall_iff`,
  `Tm.powerTm`(+`_den`, Egli-Milner), `Tm.transLax_den`, `estConcatP_den`, `Tm.estConcatP_den`. Old fold-based
  trans lemmas deleted.

Left:
- `lake build Rel.Programs.Cylinder` fails: `Rel/Programs/Cylinder.lean:14:0: (deterministic) timeout at whnf,
  maximum number of heartbeats (200000)`. It is the `transLax` check (`by Rel.Lang.Tm.transLax_den`): with that
  line pointed at a wrong lemma, everything before fusion elaborates (estConcatP, cons713, a test
  `Λ(flat(∋ S)) ⊑ Λ(flat(∋ S))` against a `flatRow` lemma all pass). So some leaf of `Tm.transCall`/`Tm.powerTm`
  is not syntactically the elaborated term and defeq unfolds `Tm.den`. Suspects: `rowOf "positions"` vs the
  literal record, `lengthRow` in `Tm.ixTm`, `.long` vs the elaborated `ℕ` object, `Tm.headAt` in `ix`.
  Next: feed transLax a wrong lemma to print the expected term (log /data/tmp/job/cyltr.log), and compare leaf
  by leaf; or test `cat° ⟨π₁ length, π₂ at(0)⟩` / `head positions(𝟙)` with a parameter that fixes α.
- est tests, fusion, stepFuse, cylLaws not yet confirmed (they come after transLax).
