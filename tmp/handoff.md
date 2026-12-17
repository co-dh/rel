# GEN-G3e handoff

Done: step 1 (49c4319), stub (a5736e0), partySet bridge + calc (2a9e659). Gates noreduce listban pointfree axioms relcore green at 2a9e659.

Left: cMax, gfoldBest, guestsBest (Rel/Lang/PartyDen.lean bridges, then calcs in Rel/Programs/Aop/A7_3_Party.lean); step 4.

Anchors:
- partySet calc: Rel/Programs/Aop/A7_3_Party.lean:92; bridge: Rel/Lang/PartyDen.lean (foldEq, foldCut, partyCut, partySetForest).
- Sem facts: cMax_sem PartyCostSem:420, gfoldBest_sem PartyGuestsSem:270, guestsBest_sem PartyGuestsSem:102.
- A bridge law cited by rel_step needs @[rel law] (else "resolves to ..., no Rel declaration").
- Needed bridges: cost r ≫ ... ↔ Cost r uN (inN = 0..40), tally r = ST r inN, (N.U×N.U) ≫ Row.max ≫ N.U = MX inN,
  est (R r)° on Λ-lists = estR, c / gfold cut by E.U = uncut fold (forest_cut is generic in S), win = W, guests = G.
