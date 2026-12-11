# STEP4 handoff (merged CYL2 5473a22)
Done: generated modules live beside their program (<M>Lean.lean: Prelude/SourceLean, Aop/*Lean); make gen-lean / gen-lean-check
over GEN_PROGS; emitter header imports Rel.Lang.Hom + each opened program's emitted module (CYL2); HomPrelude trimmed.
Left: X' switching (40 in Prelude/Source, 30 unused), RelCompile foreign @[rel] words, gen-lean-check in GATES_LIST.
CYL2 notes: listFix probe; Tm.call to a foreign def prints <prog>Lean.<x>. Probe dirs /data/tmp/CALC-LEAN/{STEP4,CYL2}.
