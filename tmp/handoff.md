# NOTIONAL-3 handoff (call 40)
- done: merged f90f8aa; built Bench.TickRun; perf of notional 1T hot in /data/tmp/set-unsorted/notional-3/prof*.txt
- perf (ms/rep CPU, 5 reps, load ~56-76): arithMap 26 (absMax 12, colArr 14), Table.read 10 (Arr.pos of frame 10), write 2.3
- finding: Arr .i64 n already carries hasNul e = false, so absMax's null test is redundant
- left: probe absMax vs metadata kscan folds (AbsProbe.lean), replace absMax by a header bound, prove, gates
