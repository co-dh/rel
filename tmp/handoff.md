# SCAN-DEL handoff

Done: removed Rel.Lang.Tm.instObj_ran (lean-refactor remove, build passed). Running: remove Rel.Lang.Tm.symDiv_den.

Findings
- `lean-refactor remove/collapse --apply` must run OUTSIDE the sandbox, alone (Quack index); it builds the whole repo (slow when Den.lean changes).
- Many `hit` lemmas are not in rel's import closure (List.sum_range_succ, List.reverseRec, List.getD_append, zero_sub_add_eq_sub,
  List.length_dropWhile_le, List.exists_mapM_eq_ok_iff): unknown constant in Rel.RepWhere/Encoding/Den context; adding Mathlib imports not authorised.
- toNat_toUInt64 collapse into UInt64.toNat_ofNat_of_lt' fails: hypothesis `x < 2^64` vs `x < UInt64.size`, omega at RepCols:883 fails.
- Queries on the worktree index trigger a lake build; use the main db for read-only queries.

Left: 0-use rows E_den, recip_union, lt_inl_inr; collapses inter_le'/union_le'/diff_le (Den.lean, sup_le_sup etc. same shape),
pairwise_range (--drop-arg 1) -> List.pairwise_lt_range, toUInt64_sub -> UInt64.ofNat_sub, exists_fun -> Classical.skolem.mp; rest to kept.md.
