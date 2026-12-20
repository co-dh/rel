# DEN-G handoff

Branch worktree-agent-a0fcfc3e88dd73b2d, base 757e1e0 (S5c WIP, red).

## Done
- 90e69e5 (a) Rel/Run/Lang/Lift.lean, Rel/Lang/Den.lean, Rel/Lang/Plan.lean:
  - Tm.unkey reads (dom(M) π₁)° instead of ⟨𝟙,⊤⟩; Tm.const runs ⊤ onto dom t. unkey_den, const_den keep their
    statements (const_den moved after Tm.dom_den; unkey_den closes by aesop).
  - Tm.compPlan: ⊤ ≫ (u ≫ w), u keeping ⊤'s target, is (⊤ ≫ u) ≫ w.
  - Tm.closeOne, last step of Tm.plan: uni(1) ≫ t for a term from Obj.one that needs keys (Tm.uni_comp_den).
- 5492d4e (b) TestArcs s uV uD, TestTopProd.ttF, Arith ten As write their universe.
- Probe /data/tmp/densteps/g-3.diff (44 modules, log /data/tmp/job/deng-3.log): needs-keys 114 -> 77.
  /data/tmp/densteps/g-4.diff after (b): TestArcs, TestTopProd have no needs-keys left.

## Classification of the old "top id" 20 (by full name, source read)
- compiler ⊤ (Tm.unkey): TestLiftDiv rdK ldK rdBody rdMix -> fixed by (a).
- Obj.one source: Arith r ds, jobshop jobs sched -> fixed by closeOne; foldsLifted.δ by compPlan + closeOne.
- source ⊤/𝟙 at a bounded object -> (b): TestArcs.s, Arith.As, TestTopProd.ttF, Domino stay turn rot hit1,
  Detab tc count, Paragraph.white, blocks.H.

## Left
- (b) Programs with calc proofs: Domino stay/turn cannot take Dom.U ≫ without new steps (Domino.lean:76-78 cite
  prodPairTopTag with g = 𝟙; Dom.U := ran ⟨Num.U, ⊤ ≫ Num.U⟩ was tried and reverted). Same risk for Detab, Paragraph,
  Knapsack, Tardy, PartyCalc, Chess (each has a Den module or calc chain).
- Λ R from a bounded K (Tardy.X, Knapsack.X, Detab.B/C, literals.lx): Λ is total on K, so K.U ≫ Λ … is needed.
- Run-time class: TestArcs.z₁, TestTopProd.t2 "a leaf on demand ran with its domain unknown".
- (c) not started: conv after plan, expand guards, star vs mu; general reassociation beyond the ⊤ case.
- (d) FixTree leafV: build's object has PF.X 1 inside Obj.fix where reify's has PF.X 0 (s5c-3.log); the build side
  shifts a closed fix under a binder. Not located yet.
