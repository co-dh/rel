# STEP4 handoff
Done (committed): Rel/Programs/PreludeLean.lean = emitter output (make prelude-lean / prelude-lean-check, cmp green);
emitter header imports Rel.Lang.Hom; HomPrelude imports PreludeLean, drops 11 defs/7 laws now from preludeLean / aopA5_7Lean;
CylinderListLean opens them; HomPrelude + CylinderListLean green (pins, #guards).
Left: X' switching in Aop modules (13 modules), Hom dom / P single source (blocked, see lessons ## STEP4), emitPatches domDef'.
