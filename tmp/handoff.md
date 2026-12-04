# E14 pieces 32/33 handoff (agent-ae972adb7cbd953d6)

## Done
- `Rel/Lang/RowB/CellsMapBody.lean` (commit 0da6e24 green): `kgather_pos_eq`, `arrGather_pos_eq`
  (gather through `Arr.pos T = .ok p` equals gather through `.pos`).
- WIP commit after it (does NOT build): `except_bind_congr`, `compExpand_pos_eq`, `keep_pos_eq`,
  `compBlocks_pos_eq`, `compWith_pos_eq`, one lemma per `Tab.comp*` step.

- Fixed (agent-a53b8185d79ee1c6a): all pos_eq lemmas through `compWith_pos_eq` kernel-check; the timeout was the
  `split` on `if 2 ^ 63 ≤ nb`, replaced by `compBlock_pos_eq` + `simp only [Tab.compBlocks, compBlock_pos_eq R hp]`.

## Left
- Piece 32 main proof `cellsMapBody_builds` (statement verbatim at
  /data/tmp/agy/split-tmp/pieces/32-cellsMapBody/draft.lean 71-83, defs `cellsMapBody`, `tabCellsMap` above it):
  - prefix: template ZipBody.lean (arrCol, cellsBoundB_builds PlanSpecPack 82, mapB, expandB_spec PlanSpecExpand 289,
    gatherCols_builds PlanSpecGather 890, posB_builds PlanSpecExpand 42, compWithB_builds PlanSpecBlocks 3918,
    decEq_buildsE, andB_builds PlanSpecPack 76 / andB_false_builds PlanSpecCompSel 266, nubB_builds PlanSpecGather 1187).
  - true branch: iteT_true_builds PlanSpecCross 401 (prefixB_builds PlanSpecPrefix 152, cellsLayB_builds PlanSpecPack
    206, canonT_builds PlanSpecGather 1245); its `he` needs Runs of the else branch `mapFoldB A B (← coreflB n X) R`.
  - false branch: iteT_false_builds PlanSpecCross 427 (coreflB_builds PlanSpecCorefl 36, mapFoldB_builds); `ht` needs
    Runs of the then branch (Runs.prefixB, cellsLayB, canonT exist).
  - Missing infrastructure: there is no `Runs.mapFoldB`. Build it from Runs.funT (PlanSpecBlocks 2004), arrCol, lit,
    call1, nilB, zeroB, `foldRoundsB_eq` (PlanSpecLam 55) + Runs.loop (PlanSpecBlocks 2562) and MapFoldB.lean's private
    runs_compB 302, runs_pairB 325, runs_peelB 389, runs_snocB 437, foldElseRuns_map 479 (make them public).
    Pattern for iteT with `hrt`/`hre`: PlanSpecCompSel 376-414, 518-529; PlanSpecBlocks 3850-3913.
- Piece 33 `cellsMapB_builds`: not started. Draft /data/tmp/agy/split-tmp/pieces/33-cellsMapB/draft.lean; import
  CellsMapBody, drop duplicated defs; funVR_builds PlanSpecLam 505-585; template memB_builds (anchors 90-256).
