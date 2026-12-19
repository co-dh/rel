module public import Rel.Run.Pull
public import Rel.BitsTest public meta import Rel.Run.Pull public meta import Rel.BitsTest @[expose] public section

/-! `Tab.pull` against `dom(c ≫ Q)`, both run, as lists of rows: an empty side, no hit, all hit, duplicate keys
and values, negative values, values outside `Q`'s span on both sides, the extreme longs, and a span too wide for the
bitmap (the `comp` path). -/

namespace Rel.PullTest
open Rel.BitsTest

/-- `Tab.pull` and `dom(c ≫ Q)` of the same tables answer the same rows, both succeeding. -/
def same (c Q : List (Int64 × Int64)) : Bool :=
  match (do Tab.pull (← tab c) (← tab Q)), (do Tab.dom (← Tab.comp (← tab c) (← tab Q))) with
  | .ok X, .ok Y => X.toList == Y.toList
  | _, _ => false

#guard same [] []
#guard same [] [(1, 1)]
#guard same [(1, 2), (3, 4)] []
#guard same [(1, 2), (3, 4)] [(5, 0), (6, 0)]
#guard same [(1, 5), (2, 6), (3, 5)] [(5, 0), (6, 1), (6, 2)]
#guard same [(3, 5), (1, 5), (3, 7), (2, 6)] [(5, 0), (7, 0)]
#guard same [(1, -3), (2, -1), (3, 0), (4, 2), (5, -4), (6, 3)] [(-3, 0), (-2, 0), (0, 0), (2, 0)]
#guard same [(1, -9223372036854775808), (2, 9223372036854775807), (3, 0), (4, 1)] [(0, 0), (1, 0)]
#guard same [(1, -9223372036854775808), (2, 9223372036854775807), (3, 0)]
  [(-9223372036854775808, 0), (9223372036854775807, 0)]
#guard same [(1, 10), (2, 1000000), (3, 20)] [(10, 0), (1000000, 0)]
#guard same [(1, -6), (2, -5), (3, -4), (4, -2), (5, -1)] [(-5, 0), (-2, 0)]
#guard same [(1, -9223372036854775808), (2, -9223372036854775807), (3, -9223372036854775806),
  (4, -9223372036854775805), (5, 9223372036854775807)] [(-9223372036854775808, 0), (-9223372036854775806, 0)]
#guard same [(1, 9223372036854775805), (2, 9223372036854775806), (3, 9223372036854775807),
  (4, -9223372036854775808), (5, 0)] [(9223372036854775806, 0), (9223372036854775807, 0)]
#guard same [(1, 0), (2, 1), (3, 2)] [(1, 0)]
#guard same (rnd 3 400 37) (rnd 5 300 37)
#guard same (rnd 7 500 64) ((List.range 64).map fun i => (Int64.ofNat i, 0))

/-- The words `xs`, each cut to `t`'s width, as an `Arr t` (`Arr.ofFn`). -/
def arrT (t : QAtomicType) (xs : List UInt64) (hu : t ≠ .u1 ∧ t.width.isSome := by decide) :
    Arr t xs.length.toUSize :=
  Arr.ofFn t _ (fun i => xs.getD i.1 0) hu

/-- `same` with `t`-valued `c` and `t`-keyed `Q`, written as words (a negative one as its two's complement). -/
def sameT (t : QAtomicType) (c : List (Int64 × UInt64)) (Q : List (UInt64 × Int64))
    (hu : t ≠ .u1 ∧ t.width.isSome := by decide) : Bool :=
  let tc : Except String (Tab .long (.atom t)) := do
    let k ← arr (c.map (·.1)); pure ⟨_, k, by simpa using arrT t (c.map (·.2)) hu⟩
  let tq : Except String (Tab (.atom t) .long) := do
    let v ← arr (Q.map (·.2)); pure ⟨_, arrT t (Q.map (·.1)) hu, by simpa using v⟩
  match (do Tab.pull (← tc) (← tq)), (do Tab.dom (← Tab.comp (← tc) (← tq))) with
  | .ok X, .ok Y => X.toList == Y.toList
  | _, _ => false

/-- A negative long as its word. -/
abbrev neg (k : Nat) : UInt64 := 0 - k.toUInt64

/-- Whether `Tab.pull` takes the bitmap path on `sameT`'s tables (`Tab.pullFits` of `Q`'s key span). -/
def fastT (t : QAtomicType) (c : List (Int64 × UInt64)) (Q : List (UInt64 × Int64))
    (hu : t ≠ .u1 ∧ t.width.isSome := by decide) : Bool :=
  match Tab.colSpan t (Tab.keyChain t) (Q.map (·.1)).length.toUSize (arrT t (Q.map (·.1)) hu).enc with
  | .ok (lo, hi) => decide (Tab.pullFits lo hi c.length.toUSize Q.length.toUSize)
  | .error _ => false

-- signed keys crossing 0 span their values (`Tab.keyChain`), so the bitmap path; q's null (the least word) is a key
-- like any other, and a value outside the span on either side reads no key
#guard fastT .i8 [(1, neg 1), (2, 1), (3, 127), (4, 0x80)] [(neg 1, 0), (1, 0), (neg 2, 0)] &&
  sameT .i8 [(1, neg 1), (2, 1), (3, 127), (4, 0x80)] [(neg 1, 0), (1, 0), (neg 2, 0)]
#guard fastT .i8 [(1, 0x80), (2, 0), (3, 0x7F)] [(0x80, 0)] && sameT .i8 [(1, 0x80), (2, 0), (3, 0x7F)] [(0x80, 0)]
#guard fastT .i16 [(1, neg 3), (2, 2), (3, 0x1FFFD), (4, 5), (5, 1)] [(neg 3, 0), (2, 0)] &&
  sameT .i16 [(1, neg 3), (2, 2), (3, 0x1FFFD), (4, 5), (5, 1)] [(neg 3, 0), (2, 0)]
#guard fastT .i32 [(1, neg 2), (2, 1), (3, neg 1), (4, 0x80000000)] [(neg 2, 0), (1, 0)] &&
  sameT .i32 [(1, neg 2), (2, 1), (3, neg 1), (4, 0x80000000)] [(neg 2, 0), (1, 0)]
#guard fastT .i32 [(1, 0x80000000), (2, 0), (3, 0x7FFFFFFF)] [(0x80000000, 0)] &&
  sameT .i32 [(1, 0x80000000), (2, 0), (3, 0x7FFFFFFF)] [(0x80000000, 0)]
#guard fastT .date [(1, neg 1), (2, 0), (3, 1), (4, 9000)] [(neg 1, 0), (1, 0)] &&
  sameT .date [(1, neg 1), (2, 0), (3, 1), (4, 9000)] [(neg 1, 0), (1, 0)]
-- a span wider than both inputs' rows: the `comp` path
#guard !fastT .i32 [(1, neg 3), (2, 5)] [(neg 3, 0), (4, 0)] && sameT .i32 [(1, neg 3), (2, 5)] [(neg 3, 0), (4, 0)]
#guard !fastT .i8 [(1, 0x80)] [(0x80, 0), (0x7F, 0)] && sameT .i8 [(1, 0x80)] [(0x80, 0), (0x7F, 0)]

-- i32: within a small span (bitmap path), and straddling 0
#guard sameT .i32 [(1, 3), (2, 5), (3, 9), (4, 4)] [(3, 0), (4, 0), (7, 0)]
#guard sameT .i32 [(1, neg 3), (2, 5), (3, neg 1), (4, 4), (5, 0x1FFFFFFFD)] [(neg 3, 0), (4, 0), (neg 2, 0)]
-- a word above the width is cut: `0x1FFFFFFFD` is `-3` at `i32`, as at `i16` `0x1FFFD`
#guard sameT .i16 [(1, 0x1FFFD), (2, 7), (3, 65533)] [(65533, 0), (8, 0)]
#guard sameT .u8 [(1, 255), (2, 0), (3, 256), (4, 17)] [(0, 0), (255, 0), (18, 0)]
#guard sameT .char [(1, 97), (2, 98), (3, 122)] [(98, 0), (122, 1), (122, 2)]
#guard sameT .i8 [(1, neg 1), (2, 1), (3, 127)] [(neg 1, 0), (127, 0)]
#guard sameT .date [(1, 9000), (2, 9001), (3, neg 5)] [(9001, 0), (neg 5, 0)]
#guard sameT .datetime [(1, neg 7), (2, 1099511627776), (3, 5)] [(neg 7, 0), (1099511627776, 0)]
#guard sameT .sym [(1, 4), (2, 0), (3, 9), (4, 4)] [(4, 0), (9, 0), (11, 0)]
#guard sameT .f64 [(1, 0x3FF0000000000000), (2, 0x4000000000000000), (3, 0x8000000000000000)]
  [(0x3FF0000000000000, 0), (0, 0)]
#guard sameT .f32 [(1, 0x3F800000), (2, 0x3F800001), (3, 0x7FC00000)] [(0x3F800001, 0), (0x7FC00000, 0)]

end Rel.PullTest
