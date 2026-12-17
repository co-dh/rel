# SPAN-POS handoff (agent-aaeb09f5afa40add6)

## Done (commit on worktree-agent-aaeb09f5afa40add6)
- Enc.isPos (Rel/Kernel/Value.lean) + RunOnly allowlist entry (Rel/Kernel/RunOnly.lean).
- Run: Vals.isSpan, cellsCols (Rel/Run/Canon.lean): a span side keys as [(atom i64, lo*e), (atom i64, hi*e)],
  e = lo<hi (3 colMap passes). Vals.pos?, cellsCat (Rel/Run/Cols.lean): span concat joins lo/hi unshifted, payload Arr.pos.
- Proofs green: Rel.RepCanon (cellsCols_ok, Tab.spanKey_iff, span_words, seenKey_span/pos, span_eq_iff, cols_arr span
  branch, Arr.get_of_isPos, sliceRows_pos), Rel.RepCols (cellsCat_cells, concat_row/concat_wf cell cases,
  Arr.pos_of_isPos, Vals.isSpan_wf), Rel.RepOrder (arr_range'_lt, ordCode_i64_lt, spanLt_of_codes, lt_of_codes).

## Blocker (design fork, stop-and-report)
- Rel/Lang/GenKBits.lean:1446 Vals.gather_ok_of_cols, cell cases. Its lo/hi validity (Enc.Valid) came only from
  ascCol_cells_valid (ascCol read lo/hi through foRWords). On the span path nothing validates lo/hi: colMap/kscan read
  through rawAll + noNul (size only), and Enc.WF lacks foRStd. So "kasc ok => gather ok" is false for a WF but
  non-foRStd lo with a pos payload. Fix needs one of: a Valid premise threaded through gather_ok_of_code into
  compSelM_reads / compTabMat_reads / ldivTabMat_reads (their r.WF / Vals.WF do not imply it), or ColB.OwnedOn false
  := Enc.Valid (core invariant change), or a validating read on the span path (a Run Enc inspection beyond isPos).

## Left
- The fork above; then remaining downstream sites (index: GenKFold comp_pos_rows, RepSums canon_pos_lt, RepSetOps,
  RepDistinct, RepTabDiv, RepTabCompBase, JoinSound ... use ValsB.cols); build Bench.TickRun.
- Step 4 (L(price) one gather) not started. Timing, out/ diff, gates not run.
