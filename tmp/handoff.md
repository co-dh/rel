# DEN-G3 handoff

Branch worktree-agent-a04c33a26956b46a1, base 02df02f (DEN-G2).

## Done
- 335e696 alpha reify rule (PF.alphaDen_heq), Prim.den_starRow, lamSimpleEst at any B, Knapsack X = K.U ≫ Λ … ≫ elems.
- 9f92bf8 fold of PF.initial G read as hylo(α°, h) (Tm.hylo_den_fold); a field of a rel word's structure read as the
  field (sumRelator.map); knapLamX : Λ(X F) est R = X ΛF est R. FixTree green.
- Plan.Tm.compPlanL: t ≫ (u ≫ w) planned as (t ≫ u) ≫ w (compPlanL_den); Blocks pin regenerated (no den errors left).

## Left
- Blocks W/ζ/plan run: inside steps' argument (Q ≫ t)°, plan has conv(… ≫ setify) (setComp under a converse), build
  conv(arg …). Needs "conv after plan" (planAt preserving WF, convTm on the planned term) or no setComp under conv.
  Dump: /data/tmp/densteps/g3-2.diff.
- Chess: remaining 16 errors are fam/Tm.lift (DEN-RX); pin at Chess:191 not regenerated (new message is 122 KB).
- Knapsack kept/knap/specFold/specSeq, Paragraph s: prelude words read by definition (DEN-T3).
- star vs mu plan rewrite, Λ(S) ≫ setify ≫ elems = Λ(S) fusion: not started.
