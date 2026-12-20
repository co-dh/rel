# DEN-G2 handoff (in progress)

Branch worktree-agent-a69e2c342235fc27e, base 19a04ff (DEN-G).

## Done
- 03299aa RelCompile.planRun: a plan that needs keys moves from ds to the read's keyed list (built, not run); an
  `output` of such a definition is an error naming the fix (write X.U).
- 1e65de2 Plan.Tm.setComp (+ setComp_den): `Λ(S) elems°` runs as `Λ(S) setify`. Log deng2-2 shows it fixed
  Detab.Compile, Literals e0, Paragraph (X -> now s), Blocks (r -> now W); NOT Arith r (plan `lam (top id)`, build
  `lam (top uni)`: the source must write ⊤'s target universe) and NOT PartyCalc partySetL.
  Elab.pfOfExp: X i counts only the open positions, so μ(G(B))'s recursion is X 0 (FixTree.leafV).
  Prim.den_of_sym and Prim.den_setify moved into Den (from JoinSound, PreludeRows).
- Sources write the universe a whole-table run reads: Tardy.X, literals.lx (`K.U ≫ Λ … ≫ elems`).

## Left
- Knapsack.X = K.U ≫ Λ … ≫ elems (edited, uncommitted): KnapsackDen xInvP, xLam, knapLamX must follow
  (knapLamX: Λ(X F) = X ΛF is false once dom X = K.U; true with est R after).
- Literals pl..mn: `(Z.U × Z.U) ≫ op ≫ Z.U` needs keys: plan rule closing `⟨π₁R, π₂S⟩` (R, S closed) by
  `Tm.prodUni (dom R) (dom S)` (law Tm.prodUni_dom_comp_den), at the top (closeOne), not inside.
- Tardy pens/chosen, Knapsack kept/knap/specFold/specSeq: plan reads prelude words by their definitions (cat° as
  conv(meet…≫outr), nil as Λ…setify elems, snoc as a pair) where the build uses rows (uncat, nil, snoc): DEN-T3 class.
  Diff /data/tmp/densteps/g2-3.diff.
- FixTree: reify has no rule for `graph (PF.initial G).alpha` (tip/bin): needs Tm.alpha G with a law
  `graph (PF.initial G).alpha = alphaDen` at a concrete G (toEl is the identity only up to defeq per G).
- Chess: reify has no row law for KStar (Kleene star); Arith.D/euclid belong to DEN-T2/T3.
- Plan rewrites (conv after plan, expand guards, star vs mu, comp association).
