# DEN-G5 handoff

## Done (commits on worktree-agent-a1cfb7e7845dbd21e)
- 069b718, 3efc810, 9782ab1: plan rule in Rel/Lang/Plan.lean. `U ≫ t ≫ V` with U, V universes
  (`Tm.uniRun`: `uni`, or `U × V` run as `Tm.prodUni`): each division of t cut to 𝟙 (through ⊓, °) takes the
  universes (`Tm.cutDiv`, `Tm.cutComp`). Proofs: Tm.cutDiv_den (equal between coreflexives), cutComp_den,
  cutDiv_WF, cutComp_WF, compPlan_den/WF cases. No sorry.
- Sources write the division universes (owner G): TestSymDiv (green), kernT2 ld rd pl plRan plOff (green, pin
  deleted), square.z (green), TestArcs z₁ z₂ z₃ (green), TestLiftDiv unlifted rows.
- Fixpoints: c, rxMu write N.U inside the μ body (as build does); c cc rxMu v run.
- (2) bisect: 757e1e0 (#rel_compile runs the plan) turned TestFixCata.y and Test.AC red; dedadf0 green.

## Classified, not mine
- reify reads a prelude word that the build reads as a row by its body (DEN-ROWS): `nil` in TestFixCata.y,
  prefixCata.xC, kernT68.f6 (plan `ran((Λ⊥ ≫ setify) ≫ elems)`, build `ran(uni ≫ nil)`); `star` in
  fixpoints rs rcs rsc rx (plan `mu(𝟙 ⊔ R X)`, build `prim star`); `loop` in kernT9.l1–l3.
- division inside `Rel.Prog.fam` (TestLiftDiv rdK ldK sdK rdBody rdMix, objVars.dF): plan keeps the fam call (DEN-RX).
- division in an object-polymorphic def (objVars uq/d at X, N): the body cannot write a universe; cutDiv does not
  enter calls. Open.
- fixpoints.f: Λ leaves of s inside μ still run on demand with no domain after B.U framing.

## Left
- (5) the rest of /data/tmp/deng4/classes.txt.
- TestLiftDiv, Fixpoints, Kern9 modules stay red on the classes above; their pins are not rewritten.
