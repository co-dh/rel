# REL-TICK-BENCH handoff
Done: Bench/Tick.lean (7 query rel_programs + load + check, tests green), Bench/TickRun.lean (driver, TICK_Q/TICK_REPS),
bench/tick/run.sh (one cell under bench.lock + cap). Data: /data/tmp/rel-tick-bench/1e8/{tick.csv,ref.csv,tick/,ref/}
(export /data/tmp/rel-tick-bench/export.sh; sums match /data/tmp/patch-bench/real-export.log).
Finding: proj at 1e8 fails: asc cannot allocate 1.57 GB key buffer for 196365682 elements under CAP_MEM_MB=24000
(peak RSS 14-15 GB); log /data/tmp/job/tick-1e8-proj-hot-10.log.
Left: matrix script + Makefile target, 1e7 size, q scripts, canon count (gdb), perf sort share, result.md, 1e9.
