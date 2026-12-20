# DEN-S5 / plan rewrites handoff (agent a511f1d0)

## Done
- Probe (env-gated, temporary): Rel/Lang/RelCompile.lean `Reify.planDiff`, called after reifyAll when REL_PLAN_DIFF=1.
  Compares (n.d.s).plan with build's term per definition (statement terms from Expand.reread; Onces at placeholders).
- Census over the 71 #rel_compile modules (job dens-9): /data/tmp/densteps/plan-diff.log, classes in
  /data/tmp/densteps/plan-diff-classes.json. 694 lines (trial compiles repeat defs): 241 same, 116 n.d.s noncomputable,
  97 no n.d.s (reify gaps), rest DIFF.

## Findings that block step 5
- n.d.s is added by addDecl without compiled code: evalExpr of it fails ("no LCNF signature" for generic ones,
  "unknown join point block_0" IR check failure when inlined into the _tmp eval def). compileDecls #[s] fixes the
  closed ones; 116 stay noncomputable (their term reaches a noncomputable constant). The run term cannot be
  gen (plan s) until every n.d.s compiles.
- DIFF classes (first differing node, plan vs build): Tm.val/comp/join/mu vs Tm.call (~120: build keeps calls/slots,
  plan inlines; call class), arg vs meet (~23: cmp rows as pair tests, Tm.cmpRows/onPairs), uni vs id/comp (~11:
  universe supply), prim vs conv (5: lazy converse kept by build), var fields (6), object mismatches (3, generic
  placeholders).

## Left
- (1) step 5, (2) plan rewrites, (3) decision T: none landed.
- Decision T: Prim.den is defined in Rel/Lang/Den.lean from rowDens; the prelude definitions live in
  Rel/Programs/Prelude/Lean.lean, downstream of Den -> defining a fused row's den as its definition is an import cycle.
- Tm.cmpRows is `partial` (Elab.lean:3188): no den lemma by induction until made structural.
- onPairs/cmpRows/.power rewrite live in Rel/Run/Lang/Elab.lean; Plan.lean would need them moved below it.
