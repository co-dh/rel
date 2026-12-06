# LEAN-FLOAT handoff (v4.36, PreludeTails / PreludeDfn)
Two causes, both "ill-typed at `.implicit` transparency" (v4.33+ checks implicit args there):
- A: `zeroCol .i64 rfl`: `rfl : isSome (ordNum .i64) = isSome (ordNum .i64)` needs `ordNum` and core `Option.isSome`
  unfolded to read as `… = true`; `rw [zeroCol_row]` (PreludeDfn 290/291) cannot assign `?h`. A local
  `implicit_reducible` on `ordNum` was not enough (probe). Fix: `zeroCol`'s `h` is `:= by decide` (Elab.lean), every
  site writes `zeroCol .i64`; lemmas taking `h` get `(by decide)`.
- B: `cast ⋯ (val …)` from `Tm.instObj.fixed` survives `simp [cast_eq]` because `Obj.inst ph σ (.atom .i64)` matched on
  `varAtoms.idxOf? t` (core `List.idxOf?` does not unfold at `.implicit`; a local attribute on `varAtoms` did not help).
  Fix: `Obj.inst`'s atom clause matches `.atom .i64` by pattern (Elab.lean), same meaning as `varAtoms` = all but i64.
State: WIP commit with both Elab changes and site edits (DfnLaw, PreludeDfn/Tails/Ord/ThinL/Head); rebuilding deps.
Check: `ELAN_HOME=/data/tmp/elan CAP_JOB=<n> CAP_MEM_MB=400000 cap lake -d <wt> env lean <file>`; log /data/tmp/job/<n>.log.
Delete this file in the final green commit.
