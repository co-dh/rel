module

public import Rel.Programs.Mss.Compile
public meta import Rel.Programs.Mss.Compile

@[expose] public section

/-! B&dM Ex 7.40, the maximum segment sum, the module `Rel.Programs.Mss`: the specification `mss` and the derived
    fold `scan` on every array over `{-2,-1,3}` of length at most 3 (the module's `small`), against a direct `List`
    computation. The old `print` lines are dropped: the module `#guard`s the rows of `x`. -/

namespace Rel.Lang.TestMss

open Rel.Programs.Mss

/-- The largest sum over the segments `drop i` then `take j`, the empty one included: no `Rel` operation. -/
def mssL (xs : List Int64) : Int64 :=
  let n := xs.length
  ((List.range (n + 1)).flatMap fun i => (List.range (n + 1 - i)).map fun j =>
    ((xs.drop i).take j).foldl (· + ·) 0).foldl max 0

/-- The arrays over `{-2,-1,3}` of length at most 3, in the order of `small`'s keys. -/
def arrays : List (List Int64) :=
  (List.range 4).flatMap fun n => (List.range n).foldl (fun xss _ => xss.flatMap fun xs => [-2, -1, 3].map (· :: xs)) [[]]

/-- Keyed by position, as `small` keys them. -/
def keyed {α : Type} (l : List α) : List (Int64 × α) := l.zipIdx.map fun (a, i) => (i.toInt64, a)

/-- Equal as sets of rows: row order is not part of a relation. -/
def seteq {α : Type} [BEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

#guard arrays.length == 40
-- `small` is `arrays`; the specification and the fold agree with `mssL` on each of the 40
#guard (prog.small.map fun t => seteq t.toList (keyed arrays)) == .ok true
#guard [prog.smallMss, prog.smallScan].all fun r => (r.map fun t => seteq t.toList (keyed (arrays.map mssL))) == .ok true
-- a list with a negative element sums less than its best segment; an all-negative one has the empty segment's 0
#guard mssL [3,-4,2,-1,2] == 3 && mssL [-2,-1,-3] == 0
#guard (arrays.filter fun xs => mssL xs < (xs.foldl (· + ·) 0)).isEmpty &&
  (arrays.any fun xs => mssL xs > (xs.foldl (· + ·) 0))
-- the rows of the module's `x` are the ones `mssL` computes
#guard (prog.xMss.map Tab.toList) == .ok ([[3,1,4,1,5], [2,0,7], [], [3,-4,2,-1,2], [-2,-1,-3]].zipIdx.map fun (xs, i) => (i.toInt64, mssL xs))

end Rel.Lang.TestMss
