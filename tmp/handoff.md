# SPAN-POS-2 handoff (agent-a78dfac65fef23d80)

## Done
- 35bf16e = c113a76 (SPAN-POS WIP) cherry-picked onto 108f4e0 (WIP was based on the revert 40903ef).
- Option B: ValsB.WFOn's six cell clauses (arr, bag, set, vec, nonEmpty, fix) end with
  `Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi)` (Rel/RepCanon.lean); ColB.valid_gathered; RepCanon green.
- Rust own::fit already refuses a non-foRStd file (crate/src/own.rs fit: c.std(n)), so the reader carries it in its type.

## Left
- Reader: ownCol/ownMap return `Kernel.foROk n e = true` (Own.lean model checks it, Rust text); readEnc, readArr,
  readOpt, readCol, readCells carry it; readValsB_wf / PF.readCols_wf give the new conjunct.
- Downstream producers/consumers of the cell clauses (RepCols, RepPack, RepStruct, RepWF, RepTabDiv, RepWFOps,
  RepCataStep, RepAlpha, TableIO, ...): count them (cost gate ~40), fix.
- GenKBits gather_ok_of_cols: WFOn premise, span branch reads it; callers compSelM_reads etc.
- Then the original plan: step 4 L(price) one gather; timing; out/ diff; gates.

## Anchors
- build logs /data/tmp/spanpos2-b*.log
