# LAST-SUM-2 handoff

Done:
- de7a705 lastBy row (runs + text), Tick last = lastBy. last: 10 ms 1T hot (q 15 ms).
- 267a527 sumBy row (runs + text), byRuns_iff shared, Tick bysym = two sumBy. bysym: 76 ms 1T hot (q 26 ms).
- out/ diff -r against /data/tmp/set-unsorted/comp-gather/out-master: identical for all queries.

Left:
- bysym is 2.9x q: two sumBy each redo runsOf, keysArePos (x2), seenSeg, sumTail and the bad-word kscan over n rows
  with a materialised colConst n 0. Sharing the marks between the two sumBy needs CSE across rows or a pair-valued sumBy.
- keysArePos dominates last (META-KERNELS, not touched here).

Anchors: Rel/RepDistinct.lean runs_row, runs_end, byRuns_iff, lastByRuns_holds, sumByRuns_holds, sumBy_holds,
Prim.den_sumByRow; Rel/Lang/GenSound.lean rowOK_sumBy (h49); Rel/Run/Lang/GenK.lean kernRows sumBy restored.
