# WHERE-ROW-3 handoff
Done (commit on branch worktree-agent-a756e7163ac326826):
- Rel/Run/Lang/TmGen.lean: Tm.CmpLit/ltId?/cmpLit?, maskAnd, Tm.domFilt, Tm.filt? (mask evaluator), Tm.FilterBody/filterBody?,
  Tab.filterPos, GenK.filterBy, Tm.filterGen; Tm.gen's .arg case calls Tm.filterGen (xc built once, passed to other).
- Rel/Lang/FilterSound.lean: prefix_or_zero, Tab.keysArePos_spec, Lang.Tab.filterPos_wf (proved).
- Rel/Run/Distinct.lean: keysArePos only (distinctRuns, DistinctTest dropped).
- out/ diff -r vs out-master: identical, all 8 queries. where 1T hot: 62/110/50 ms (fresh process).
Left (NOT mergeable): Rel/Lang/GenSound.lean has two sorry lemmas, Tm.filterGen_wf and Tm.filterGen_reps
(just above Tm.gen_wf_spine); move them into FilterSound with proofs:
- filt?_spec: induction mirroring Tm.filt? (comp: maskAnd and colMap_raw .and; dom: Prim.den_of_find -> den_domRow;
  cmpLit: Peel.den, den_cmpRelRow true with 𝟙, colMap_post, Arr.read_sound, Arr.get_i64; leaves: Tm.sel?_spec
  (GenSound 1615, move it to FilterSound)).
- filterPos_spec: keysArePos_spec, whereCol_spec/whereCol_mem/whereCol_size, ValsB.gather_row, Arr.pos_get,
  lt_sorted_unique + Obj.lt_atom for ascDen; body den via Val.bind_of_ne/Val.bind_self, den_ascRow, den_pullRow.
- runE_empty (GenSound 2402) gives x.WF ∧ rep x = X from xc's Reps.
