# WHERE-ROW-4 handoff

Branch worktree-agent-a1a273b9c0b956630.

## Done
- Merges: 05e191e (WHERE-ROW-3) and 08c37dd (SEG-RUNS-2), conflicts resolved as the coordinator directed (4db0271).
- Part 1 (e41019b): Rel/Lang/FilterSound.lean proves Tm.filt?_spec, Tab.filterPos_spec, Tab.filterPos_wf,
  Tm.FilterBody.den, Tm.filterGen_wf and Tm.filterGen_reps; no sorry. Tab.filterPos refuses n >= 2^63 (the keys are
  Int64 positions); Tm.FilterBody pins its middle objects at ℕ.
- Part 2c (b355c93): crate/src/scatter.rs `ordered` writes a width-0 index block under `.last` as its last row.
- Gates: syms ok; out/ of all 8 tick queries equal to meta-kernels/out-master (diff -r rc=0).

## Left
- Part 2b (one colMap chain for the time window, price tested only at survivors) is not built: it changes Tm.filt?
  from a mask over n rows to a selection (K, sel, values at sel), so filt?_spec, filterPos_spec and their proofs are
  restated; out of this agent's call budget.
- The run-time keysArePos stays (META-KERNELS makes it cheap).

## Anchors
- Tm.filt? / Tm.domFilt / Tab.filterPos / GenK.filterBy / Tm.filterGen: Rel/Run/Lang/TmGen.lean around lines 440-560.
- Proofs: Rel/Lang/FilterSound.lean.
