# TAKE5-GROUP handoff (checkpoint at call 40)

## Done
- q reference: /data/tmp/set-unsorted/take5-q.txt (take5 30.8 ms, rtake5 28.8 ms, 1 thread hot).
- Tm dump: /data/tmp/set-unsorted/take5g/*.txt. dist elaborates to `Tm.prim distinct`: the frameGroup port resolves
  to a row before forms exist, so a row with prelude `Rel.Programs.frameGroup.aggregateCol` is reached the same way.

## Plan (left)
- New row `aggregate`-on-runs: den `Lang.byDen T F`, prelude frameGroup.aggregateCol; runs path = runsBy (k,f,e),
  cells [f, e+1) over `Arr.pos n`, F run on the K cells (take = splitAt O(K)); else byText fallback.
- Touch points: Syntax row + kernRows (GenK), Den RowCode/rowDens/Prim.den_*, Hom Row.*, GenSound rowOK_*,
  RepDistinct (byRuns_iff, byText_holds), Run/Distinct.
- Then A/B vs master, 8 tick queries + take5/rtake5, diff -r out/, gates.

## Anchors
- Rel/RepDistinct.lean byRuns_iff 521-624, byText_holds 710-761, sumByRuns_holds 1115-1246.
- Rel/Lang/GenSound.lean rowOK_sumBy 1060-1089; Rel/Run/Lang/Syntax.lean sumByRow ~438.
