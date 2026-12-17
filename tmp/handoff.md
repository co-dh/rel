# KSCAN-MUL handoff (in progress)
- base master 5e56210 + merge 409190c (NOTIONAL-3)
- microbench: crate/src/scan.rs kscan_tests::kscan_mul_bench; driver /data/tmp/set-unsorted/kscan-mul/bench.sh <wt>
- profile (1T, 9.8 ms kscan): unpack 2.4, pack 2.2, staged memcpy 1.9, per-block probes 0.8-1, for_meta 0.5, mul 0.6
- bench now maps the real tick files (own::map_at, atom 4); unloaded 1T kscan min 5.5 ms (q 6); perf1: pack 1.35, unpack 1.25,
  memcpy (staging) 1.05, probes ~0.5, for_meta 0.44, mul 0.36
- left: probes skip, width-specialised unpack/pack, real-data bench via own map, Lean probe for open/compute/write
