# GEN-J9 handoff

Done (gates noreduce listban pointfree axioms green at 6f7b389):
- 4f53198: Core fold_corefl_le (+ _step); thinningList / Prelude.thinningFold under invariant E (book: E = 𝟙).
- 6f7b389: knapSpec premise-free in Rel/Programs/Aop/A8_4_Knapsack.lean (rel_step calc); den bridge in
  Rel/Lang/KnapsackDen.lean (Inv, D, knapInvClosed, subInv, knapNilT, knapSnocT, knapFoldInv, xInv);
  ysum/sumDen_nn moved to Rel/Lang/Laws/Ysum.lean (MssSafe, PartyCost import the old prelude; rel_module refuses).

Left: knapLaws still takes the global premises (hR1/hQ1/hc false). Plan: primed R', Q', within' with global BinThin,
agreement with R, Q, within on D-packings, thinningFold at E = D with hh from knapFoldLe-style pointwise lemmas.
Table: /data/tmp/sd-port/GEN-J9.tsv.
