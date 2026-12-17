# META-KERNELS handoff
Done (branch worktree-agent-a15328944d288814f):
- 178ccef kscan: positions blocks answer from metadata (Col::ends, Col::run, Scan::pre_run, same-slope rule).
- 9cba173 own write: copy_file_range for an unchanged mapped column, write(2) only on EXDEV/EOPNOTSUPP before a byte.
- last commit: seg_bits shift word-wise; kscatter answer blocks no ix block's bounds meet are one word (Moving.k);
  #guards in Rel/Kernel/ScanTest.lean and Rel/Kernel/ScatterTest.lean; Rust tests kscan_answers_positions_from_metadata,
  empty_input_is_the_fill (KONST), unreached_blocks_are_the_fill.
Measured (1T, hot, /data/tmp/set-unsorted/meta-kernels): keysArePos 1e7 ~0.51 ms (ne ~0.2, or ~0.31) vs 4.6 ms;
tick out/ diff -r vs master: identical (8 queries); proj 2 ms -> 0 ms; notional 21 -> 11 ms; distinct ~250 ms unchanged
(master's tick distinct does not call keysArePos: 08c37dd is not in master).
Left: keysArePos at ~50x its floor (~10k block headers); the rest is per-block Sink cost (sink_run, staged, write_nul).
