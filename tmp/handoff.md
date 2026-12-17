# POS-META handoff
Done: Arr.pos is Enc.pos (no kscan); Arr.pos_get, Vals.tau_spec reproved; edited modules + Rep*/Run users +
Bench.TickRun green; gates axioms pointfree listban noreduce green; build.sh syms ok (17 qlean_* = RELK 11 + RELIO 6).
Tick out/ diff -r vs comp-gather/out-master identical (8 queries, every file rewritten by this build).
proj 1T hot 3/2/3 ms (TRUST-DISK base 6/6/7); floor 0.5 ms (cp, reflink); rest is qlean_own_write (~90%).
Anchors: Rel/Run/Cols.lean Arr.pos; Rel/RepCols.lean Arr.pos_get; Rel/RepTabDiv.lean Vals.tau_spec.
Profile: /data/tmp/set-unsorted/pos-meta/prof.txt.
