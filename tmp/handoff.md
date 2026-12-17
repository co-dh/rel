# BYSYM-2 handoff
Done: runSum (sumFits guard + groupFold fast path, sumTail fallback), runSums over tuples, sumByRuns_holds/sumBy_holds
proved (Rel/RepDistinct.lean); sumAt on products (Den). Bench/Tick.lean keeps two sumBy calls.
Left: tuple text sumBy(sym, <ps, size>) needs Tab.sum (Rel/Run/List.lean:160) at products plus its proof
(Rel/RepSums.lean sum_holds, Rel/RepWF.lean sum_wf), then restore the elaborator part of cc4371f
(Syntax Prim.pointwise, Elab Use.row/St.row/OTy.factors, Expand useDef, TmGen ToExpr).
