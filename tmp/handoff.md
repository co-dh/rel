# BYSYM-2 handoff (WIP)

Done:
- merged 15c76fb (LAST-SUM-2); before timing /data/tmp/set-unsorted/bysym-2/before.txt (bysym 50 ms, last 3, distinct 2).
- Den.sumAt widened to products (componentwise, q's sum of tuples).
- Run/Distinct.lean: sumFits (abs-or bound, one kscan ends), runSum (fast: groupFold .add + keep 1; slow: old sumTail
  path), runSums over tuples, sumByRuns over any D, sumBy without the atom split. Builds.

Left:
- RepDistinct.lean: runSum_ok / runSums_ok / sumByRuns_holds / sumBy_holds for the new code (old proof pieces reused).
- Bench/Tick.lean bySym = one sumBy over (price*size, size) reassociated.
- timing, gates, out/ diff.

Anchors: Rel/Run/Distinct.lean sumFits..sumBy; Rel/RepDistinct.lean sumByRuns_holds (old, to rewrite).
