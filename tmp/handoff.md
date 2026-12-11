# GEND handoff

## Done (commit GEND on top of d4674a0)
- 1a S2_20: rel_hom laws in Rel/Lang/Hom.lean (commit 0ecd61c), S2_20 in GEN_PROGS.
- 1b Mss/A8_4_Knapsack: Rel/Lang/PreludeBridge.lean ordRelDen_prelude; simproc
  Rel/Lang/HomLit.lean ordRelPrelude (decides t.intOrd, takes the if at literal s, whnfR the object).
- 1c AnyPull: Embed thmTm instantiated the proof type at sigma even when the certificate binds none (no object var),
  eating the first hypothesis; now only a List binder takes sigma.
- Party: HomLit.uni_comp takes Y as a plain relation (no Obj B to infer); PreludeBridge.corefl_conv.
- 4 Mss range: FIXM's elabText (merged 4807150).
- 5 A5_5_TypeFunctor: sigma by certificate position; theorem prints only parameters t.rel binds.
- GEN_PROGS += A5_5_TypeFunctor Mss AnyPull Party A8_4_Knapsack.

## Left
- 2 Edit nextcol: family argument substituted textually into an inlined call body (tm's Tm.call arm); needs
  family semantics, not attempted. Also Gen.sumV/Row.flat vocabulary (others).
- full make gen-lean green (/data/tmp/gend/genall2.log), gates axioms clean on the 5 new modules; committed.
