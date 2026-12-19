module public import Rel.Run.Distinct
public import Rel.BitsTest public meta import Rel.Run.Distinct public meta import Rel.BitsTest @[expose] public section

/-! `Tab.distinctRuns`: a frame column in runs answers each run's first value numbered from 0; values out of runs
or keys that are not the positions answer `none`. -/

namespace Rel.DistinctTest
open Rel.BitsTest

def runs (c : List (Int64 × Int64)) : Option (List (Int64 × Int64)) :=
  match (do Tab.distinctRuns (← tab c)) with
  | .ok (some X) => some X.toList
  | _ => none

#guard runs [(0, 1), (1, 1), (2, 2), (3, 2), (4, 2), (5, 5)] == some [(0, 1), (1, 2), (2, 5)]
#guard runs [(0, -3), (1, 7)] == some [(0, -3), (1, 7)]
#guard runs [] == some []
#guard runs [(0, 0), (1, 1), (2, 0)] == none
#guard runs [(1, 1), (2, 1)] == none
#guard runs [(0, 1), (2, 1)] == none

end Rel.DistinctTest
