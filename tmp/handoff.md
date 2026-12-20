# DEN-G3 handoff (in progress)

Branch worktree-agent-a04c33a26956b46a1, base 02df02f (DEN-G2).

## Done (not yet built together)
- Laws/Lambek: PF.El_eq, PF.toEl_heq, PF.alphaDen_heq (HEq F.alphaDen (graph (PF.initial F).alpha), every F; checked in beam).
- RelCompile reify, graph branch: `graph (PF.initial G).alpha` -> `Tm.alpha G rfl`, proof eq_of_heq (PF.alphaDen_heq G).
- Den: Prim.den_starRow (starRow at A⟶A given T = KStar.kstar T): a row law keyed by KStar.kstar (Chess R∗).
- Laws/Prog lamSimpleEst at any target B (was S : Y ⟶ long); proof via lamFusionDom.
- Knapsack.X = K.U ≫ Λ … ≫ elems; KnapsackDen xInvP, xLam (K.U), knapLamX (Q) : Λ(X F) est Q = X ΛF est Q;
  A8_4_Knapsack:72 cites (knapLamX R).symm.

## Left
- build: FixTree Chess Knapsack.Compile KnapsackDen A8_4_Knapsack Blocks.Compile (job deng3-2); pins Blocks:51, Chess:191.
- item 4 plan rewrites (comp association, conv after plan WF, star vs mu, Λ(S) setify elems = Λ(S)).
