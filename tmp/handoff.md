# KSCAN-MUL handoff

- done: merged 409190c and 45655ac; kscan_mul_bench (ignored test, real tick files, checks the output block by block);
  Scan::varies: per block, the probes (word/scale/shift/ends) decline a varying x*y block at one read.
- measured (perf script on the Lean MulProbe, share of qlean_k_scan's user samples): probes 23% -> 3%.
- wall clock: machine at loadavg 25-63 the whole session; Lean compute 8.0 ms min at load ~12 before Scan::varies,
  not re-measurable since (24-28 ms at load 63). Notional TickRun 19/21 ms at load 26.
- gates: diff -r out/ vs master (8 queries) identical; crate/build.sh syms rc 0; make axioms pointfree listban noreduce rc 0.
- left: staged memcpy (~1.7 ms of 8, derive-doc D4 fork); res_pack unmasked-store / whole-group loads tried, unmeasurable
  under load, not landed; re-time compute on a quiet machine.
- anchors: crate/src/scan.rs Scan::varies, ScanProd.varies; /data/tmp/set-unsorted/kscan-mul/{MulProbe.lean,probe.sh,bench.sh,diff.sh}
