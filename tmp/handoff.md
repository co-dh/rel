# META-KERNELS handoff
Done: kscan reads Enc.pos blocks from metadata (Col::ends/run/pre_run in crate/src/scan.rs; konst_blk same-slope rule);
merged POS-META 60ac36f; own::write copies a mapped column unchanged via copy_file_range (os::copy_all, own::source).
Rust tests: kscan_answers_positions_from_metadata, write_copies_a_mapped_column pass.
Left: Lean #guard for pos in Rel/Kernel/ScanTest.lean; build RelRun Bench.TickRun; probe keysArePos; tick out/ diff;
time distinct + proj; gates axioms pointfree listban noreduce; crate/build.sh syms; lessons.
Files: /data/tmp/set-unsorted/meta-kernels/
