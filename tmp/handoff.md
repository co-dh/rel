# DEN-S5b handoff (agent a0f90b21, base c2fc71e)

## Done
- 1a (commit after ccf86db, amended): reifyDef compiles each n.d.s right after addDecl, synchronously, in reading order;
  a compile failure throws naming the definition (compileDecls with logErrors := true; logErrors := false SWALLOWS the
  error and marks the decl noncomputable, CoreM.lean:940). Census /data/tmp/densteps/s5b-2.log: 0 eval failures (was
  116). The "unknown join point" of S5 does not reproduce when compiling at reifyDef (s5b-4: TestFixCata, AC, ObjVars,
  ListsLifted, ArithLifted, no extract_closed override): it came from the probe's late compile.
- Probe: REL_PLAN_DIFF=<log path> (RelCompile.lean planDiff). diffAt w v: w = BUILD, v = PLAN. "p against `c`": the
  path p is build's constructors, c is plan's constructor. S5's handoff read it the other way.

## Findings
- Call class (~150 rows, "comp / val against call" etc.): build INLINES (`.tm r (some c)` with calls = false; rule L
  expansion in `.call`/`.callE`), plan keeps reify's Tm.call. Plan needs: 0-ary call -> body (lemma: closed body's
  den independent of the valuation), rule L call -> expansion (Tm.subst den lemma, missing).
- 1c: Plan.lean already imports Elab (Plan -> ConvSpec -> Rel.Run.Lang.Elab); onPairs / Tm.cmpRows resolve there. No move
  needed for access. .power is inline in build over Pre: needs extracting as a Tm pattern.
- 1d blocked: the Rel.Prog words (Hom.lean) are defined by Den.lean's den functions (lamDen 549, elemsDen 546,
  nilDen 114, estDen 533, ordRelDen 942, succOn 919, stepOn 913, memDen 521, loopDen 965), same file as rowDens (986)
  and Prim.den (1063). Prelude/Lean.lean -> Laws.Prog -> Hom -> Laws.Elems -> Den. Moving the prelude below Den needs
  Den.lean split (den functions down, rowDens/Prim.den/Tm.den above Prelude.Lean) and the Laws modules in Prelude's cone
  that use Tm.den/Prim.den/rowDens (Laws/Map, Elems, AopA5_3, RowDen, Relator, FoldUP, Absorb, Power, PreludeRows)
  moved above it.

## Left
- 1b cmpRows structural (as a non-recursive node rewrite in compPlan); 2 plan rewrites; 3 step 5; 4 decision T.
- Stale #guard_msgs pins (old "simp leaves" warnings) in the modules built: TestFixCata, Test.AC, Test.ObjVars, ...
