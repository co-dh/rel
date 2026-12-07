# CALC-PLACE part V handoff

Done (WIP, not built):
- Grammar.lean: `leanTokens`/`byTactic` (tacticSeq with Lean's token table), `cReason` gets `(" by " byTactic)?` (t[5]).
- Syntax.lean: `Why.thm`/`Why.hyp` get `(tac : Option Lean.Syntax)`; local `ToExpr Syntax` via `synExpr` (positions
  dropped).
- Embed.lean theoremDecl: reads `tac`, refuses `≜ n by`.

Left:
- Update `Why` patterns: Embed certifyCalc (~842-890), Expand ~1165/1199, Diag/Export Why.text, Diag/Walk lawMark.
- certifyCalc: branch at whole/lawInContext (~945): with `tac`, run it (`Term.withoutErrToSorry`,
  `Tactic.withoutRecover`) on `expected` with the law `pr` asserted as `h`; error on remaining goals / sorry / logged
  errors.
- Rel/Core/Rel.lean: `@[gcongr] comp_mono, rpair_mono, recip_mono` (Mathlib has none for Relation.Comp/flip; import
  Mathlib.Tactic.GCongr.Core).
- EmbedTest: = and ⊑ `by` steps, a failing one with #guard_msgs; ListFix downLax 104-106 -> `by simp only [Tm.den] at h ⊢; gcongr`.
- Measure downLax heartbeats before/after.
