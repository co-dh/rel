# DEN-G5 handoff

## Done
- 069b718: plan rule Tm.cutDiv/cutComp (Plan.lean): `U ≫ t ≫ V`, U V universes (`.uni`), each division of t cut to 𝟙
  (through ⊓, °) takes U V as universes; Tm.cutDiv_den, cutComp_den, cutDiv_WF, cutComp_WF; compPlan_den/WF cases.
- TestSymDiv: byDef, sd written `N.U ≫ … ≫ N.U` (owner G); module green.
- (2) bisect: 757e1e0 (#rel_compile runs the plan) turned TestFixCata.y and Test.AC square.z red; dedadf0 green.

## WIP (uncommitted edits in this commit)
- TestLiftDiv: rd₀ rd₁ ld₀ ld₁ sd₀ sd₁ rdMix₁ wrapped in N.U; these run now.
  Still red: rdK ldK sdK rdBody rdMix (division inside a `fam` body; wrapping the body in N.U gives
  "⊤ ran with its domain unknown"): lifted-division class, not covered by cutComp.
- Kern2: ld rd wrapped; run now. Still red: pl plRan plOff (division at N × N; universe on N × N is not a `.uni`).
  Fix: generalise cutComp's `.uni` test to a coreflexive Tm (uni, prod of coreflexives) with its den lemma.
- Stale pins in TestLiftDiv/Kern2 not yet rewritten.

## Left
- (3) Λ(S) ≫ setify ≫ elems fusion; (4) star vs mu; (5) classes.txt classification.
