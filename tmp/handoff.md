# LTH2 handoff (call 40, no code yet)
Done: orientation. Doubled ns source: Rel/Run/Lang/Expand.lean:648 `emitter ++ key` with key = full callee name.
Plan: LeanOut.module prints each lean row from env const n.X' type (fvar replacement of p.x.rel -> pLean.x), proof
`simpa only [rel_den, rel_hom] using n.X'`; module write moved after elabLean of leans (Embed define ~3390).
Probes: /data/tmp/lth2/.


## Probe 2 (T1, /data/tmp/lth2/p3.lean printer with pp.analyze + markImpObj)
- 18/31 rows green in a module = base emit + section(open scoped Rel.Core.Rel) + rows.
- 9 fail: emitted def's Obj implicits not inferable from El types (zipF ↔ List X0.El); fix: print replaced head as @x A B (mdata pp.explicit), Type binders of the source (.rel of N) mapped to Obj via X.El.
- 3 wait on CYL2: movesLax', movesTotal', zipFLax2' (emitted moves inlines listFix.up body; source keeps listFix.up.rel).

# STEP4 handoff (merged CYL2 5473a22)
Done: generated modules live beside their program (<M>Lean.lean: Prelude/SourceLean, Aop/*Lean); make gen-lean / gen-lean-check
over GEN_PROGS; emitter header imports Rel.Lang.Hom + each opened program's emitted module (CYL2); HomPrelude trimmed.
Left: X' switching (40 in Prelude/Source, 30 unused), RelCompile foreign @[rel] words, gen-lean-check in GATES_LIST.
CYL2 notes: listFix probe; Tm.call to a foreign def prints <prog>Lean.<x>. Probe dirs /data/tmp/CALC-LEAN/{STEP4,CYL2}.
