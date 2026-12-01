# SET-TYPE step 1 handoff (agent a89798d, continuing a61e5a9; then a465475)

(a465475) Branch rebuilt on base 30cf08a by cherry-pick (a85e533's stray empty `.claude/*`, `.mcp.json` dropped).
TableIO unblocked at 888d693: `checkSet` (Run/Table) checks each owned set cell ascends, called from `fillBad .set`
and `readValsB .set` (`unless o`); `checkSet_ok` gives `readValsB_wf`/`fillBad_wf`. TableIO, PlanSpecGather, RepPack
green. RepWF `sum_wf` has its `.set` alternative (unbuilt). Next: `make build`, fix the next red importer.


Green now (`lake build` of each): RelRun, `Rel.RepCanon`, `Rel.RepOrder`, `Rel.RepCols`, `Rel.RepPack`,
`Rel.Lang.PlanSpecGather` (arms added; its build was not reached again after the edit, rebuild it first).

Done:
- `ValsB.WFOn (.set b)` = the `arr` clause ∧ `∀ i, P i → (sliceRows lo hi i (ValsB.row f)).Pairwise b.lt`
  (5 conjuncts: lo, hi, bounds, payload, ascending), as `fix` carries `TreeOK`.
- `ValsB.row_of_codes_arr`, `ValsB.codes_of_row_arr` (RepCanon): the `arr` case with the payload IH as a hypothesis;
  `.arr` and `.set` both call it (`.set` through `Obj.setRd`/`dif_pos` on the ascending clause).
- `ValsB.cellsOkOn (.set b)` (Run/Cols) now also checks each owned cell ascends, so `cellsOkOn_wf` holds.
- Refused-like-`fix` arms: PlanSpecGather (regVals `[]`, ColsOf `False`, the rest `.elim`), RepPack (pack is `pure x`).

Blocked: `Rel/Lang/TableIO.lean` "Missing cases" at 143 (`ValsB.Shape`), 254 (`fillBad_wf`), 343 (`readValsB_wf`).
`readValsB_wf` concludes `WFOn`, which for a set needs each owned cell ascending, and `readValsB`/`fillBad`
(Run/Table) do not check it yet (the load-check placeholder). Either add that check to `fillBad`'s `.set` arm (as
`checkTrees` for `fix`) or decide otherwise. `ValsB.Shape (.set _)` can be the `arr` clause.

Not reached yet (stop at TableIO/RepPack chain): every other importer in `uses Rel.Obj.fix` (RepWF, RepLevels,
RepStruct, RepSums, RepAlpha*, RepCata*, RepTree*, PlanSpecNone/Concat/Blocks/PackB, ConvSpec, GenKBits, Lambek, ...).
Build list: see the `lake build` line in /data/tmp/job/settype7.cmd.
