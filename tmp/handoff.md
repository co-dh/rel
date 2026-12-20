# DEN-G4 handoff

## Done
- bb680fb: conv after plan. `planAt` plans `R` before `convTm`; `Tm.planAt_WF`, `convTm_WF` (one induction as
  `convTm_den`), WF kept by subst/spine/expand/fuseLam/setComp/topComp/compPlan/compPlanL. Plan.lean builds.
  It does not fix Blocks guards 19-20 (W's closed conv fails at `call Rel.Prog.fam`: DEN-RX's class).

## Found (not caused by bb680fb: same failure with the conv change and with compPlanL reverted)
- The branch is red on ~15 rel_program modules: "a leaf on demand ran with its domain unknown"
  (TestFixCata, Test.AC, TestArcs, TestSymDiv, Test.ArithLifted, Test.ListsLifted, Test.ObjVars, Prefix, ...).
  Log /data/tmp/job/deng4-4.log. Since DEN-S5c (757e1e0) #rel_compile runs the plan, and the plan differs:
  - divisions: build `rdiv val val uni uni`, plan `rdiv val val id id` (TestSymDiv.byDef, TestLiftDiv.rd*, ld*,
    kernT2.rd/ld/pl) -- the run of `id` needs a known domain. Class: division universe (none of DEN-T3/RX/NAT8).
  - Λ(S) ≫ setify ≫ elems where build has `uni` (TestFixCata.y, prefixCata.xC, kernT68.f6): item (3).
  - `comp uni (top uni)` where build has the expanded prelude row (square.s, TestArcs.s/st/z*, Paragraph.*): DEN-T3.
  - `mu` fields differ (fixpoints.*, kernT2.fm, kernT9.*): item (2), star row vs mu.
- Full grouping by first differing constructor, each with full names and one build/plan pair:
  /data/tmp/deng4/classes.txt (from REL_PLAN_DIFF=/data/tmp/deng4/pd-all.txt).

## Left
- (2) star row vs mu, (3) Λ(S) ≫ setify ≫ elems = Λ(S) fusion: not started.
- Division universe: plan must write the division's universe as build does (uni), or the run must run `id` from
  the other side.
- Bisect which DEN-G/S5 commit turned the rel_program modules red (build TestFixCata at 757e1e0, 90e69e5, 1e65de2).
