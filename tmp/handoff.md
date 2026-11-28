# FIXF-6 handoff

Done (RelRun builds green): Lang.PF indexed by Bool (Core.lean ~420), Obj.fix, PF.Sh/El/dflt/base, ValsB (.fix _) = Unit placeholder,
all `.fix` arms in Rel/Run/* (Gather, Canon, Cols, SetOps, Pack, Struct, Asc, Table, Lang/{Tm,Syntax,Elab,Expand,Plan,EmitC}),
hand-written Obj.decEq/PF.decEq, manual ToExpr (Expand objExpr/pfExpr), PFS + PFS.fixable (Elab), Relator.lean gains {b}.
Rel/Lang/Laws/Lambek.lean written, NEVER COMPILED (needs Rel.Lang.Laws.Relator built first).

Failing in `lake build Rel` (log /data/tmp/job/f6rel.log), later modules not yet reached:
- Rel/ObjOrder.lean:31:2 Missing cases: (fix _), (Subtype.mk _ _)
- Rel/ObjOrder.lean:83:2 Missing cases: (fix _), (Subtype.mk _ _), (Subtype.mk _ _), _, _, _
- Rel/RepCanon.lean:516:2 and :543:2 Missing cases: _, (Obj.fix _), n, ()
Left: fix those + whatever follows; compile Lambek.lean; Tm.alpha leaf + Den (needs an arm in every Tm match) and Elab hylo(α°, h)
for source fix F (no OTy.fix / surface syntax yet; PFS.fixable is the rejection at index false).
