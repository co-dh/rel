# WHERE-SEL handoff

Branch worktree-agent-a8657c69489dd6ef9 (merged 0642536; 45655ac already in base). Done.

## Done
- Rel/Run/Lang/TmGen.lean: Surv, Surv.narrow, Tm.filt? on survivors, Tm.keep?, Tab.filterPos on final positions.
- Rel/Lang/FilterSound.lean: filt?_spec, Surv.narrow_spec, keep?_spec, filterPos_spec/wf; GenSound unchanged.
- Gates axioms pointfree listban noreduce rc=0; crate/build.sh syms rc=0; tick out/ = master for 8 queries.
- where 1T hot: min 12 ms total (was 41); files /data/tmp/set-unsorted/where-sel/.

## Left
- Optional: time conjunct lo+hi+and is 3 n-row scans (~2.7 ms vs 0.8 floor): one range chain on one colMap.
