# DEN-S5b handoff

## Done (commits on worktree-agent-a0f90b21f64ecec14)
- 374122b 1a: n.d.s compiled in reifyDef right after addDecl (RelCompile.lean, compileDecls, error = definition's error).
- 698a49a 2a: Tm.spine / Tm.spine_eq / Tm.expand / Tm.expand_den in Rel/Lang/Plan.lean; planAt false on .arg/.call applies
  Tm.expand (rule L: all args given, each param used <= 1, no capture; via Tm.den_call). Probe prints both terms.
- 46f8373 2b: Rel/Lang/Hom.lean domRow_den, ranRow_den: reify reads Prog.dom/ran as the rows (leafLaws keyed by dom/ran).
- 5d76ee3 pins: stale "no ...den" warnings deleted; remaining reify gaps (other agents' classes) pinned as errors;
  stale option rel_compile.src dropped (Prefix, AnyPull).

## Census (REL_PLAN_DIFF, /data/tmp/densteps/s5b-9.log, 71 modules, valid run): 324 same of 659 rows (s5b-2: 241/694).
Pinned modules rebuilt later without the probe: rerun the 71-module build with REL_PLAN_DIFF after the next
Plan/RelCompile edit to get a full census; compare per definition name.

## Left (diff classes, plan vs build, examples in /data/tmp/densteps/s5b-7.log, s5b-8.log)
- conv: planAt false (.conv R) gives the unplanned R to convTm, so calls under conv are never expanded
  (TestFloatObj.aConv: build (conv val), plan (conv (call a val))). Fix needs (R.planAt false).ConvOK, i.e. WF kept by planAt.
- comp association: build nests left, plan right (TestGenericLit.pc, TestFloatObj.d).
- kept call name: build `call f`, plan `call Rel.Lang.Test.arithLifted.f` (check the generator's shared-code lookup).
- Tm.expand lacks build's `!calls` and `!xs.isEmpty` guards: check rows where build keeps a call and plan does not.
- var numbering (TestFloatObj.both: build var 2 var 3, plan var 0 var 1); star row vs mu (fixpoints.rs); setify vs conv elems.
- universe cuts (decision G): build adds uni|id around arithmetic and mu bodies; plan has none. Stage 3.
- 1b cmpRows: reify reads «<» U as arg (prim <) U directly; the cmpRows pattern only arises from build's prelude expansion.
- 1d / 4 BLOCKED: Prelude/Lean.lean -> Laws.Prog -> Hom -> Laws.Elems -> Den; Prog words are defined by Den.lean's
  den functions (lamDen, elemsDen, nilDen, estDen, ordRelDen, ...), same file as rowDens/Prim.den/Tm.den. Needs Den.lean
  split (den functions below, rowDens/Prim.den/Tm.den above Prelude.Lean).
- 3: run term gen (plan s), delete build path; merge DEN-LIFT 8c67552 then; check its .top .id under G.
- Probe REL_PLAN_DIFF (RelCompile.lean planDiff) is still in: delete or make a gate before merge.
