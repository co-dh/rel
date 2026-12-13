# REL-TICK-BENCH handoff
Done (1e7 tier): Bench/Tick.lean, Bench/TickRun.lean, bench/tick/{run.sh,matrix.sh,tick.q,export.sh}, make tick-bench.
Result: /data/tmp/rel-tick-bench/result.md, cells /data/tmp/rel-tick-bench/cells.txt. 1e8/1e9 stopped by owner decision.
Findings: 1e7 last rc=124 (asc::lex_ranks); 1e8 proj asc key-buffer allocation failure at CAP_MEM_MB=24000.
