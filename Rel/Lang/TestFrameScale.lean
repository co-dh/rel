import Rel.Programs.FrameJoinCalc

rel_module

/-! Plan M3: the frame verbs on a GENERATED frame of `n` rows, row `i` = (`i mod 100`, `i`), built from `𝟙` and
    `mod`, checked against closed forms. With `T = n/100` rows per key, the rows of key `k < 50` are `i = k + 100t`,
    `t < T`, so the filter keeps `50T` rows, key `k`'s sum is `Tk + 100·T(T−1)/2`, and the join with
    `y : k ↦ (k, k+1)` keeps every kept row and sums its `k+1` to `T·(1+…+50) = 1275T`. Each pipeline row takes the
    generator `g` (the positions `0…n−1`) and the position universe `U`, so a size is an application to another
    argument (`Bench/FrameScale.lean` runs 10⁴ and 10⁵).
    Not ported (left in `TestFrameScaleT.lean`): `frameScaleT3`, the generator on a DECLARED `obj M = 0…49999`.
    Its positions at `M` are refused: `FrameCalc`'s frames are positioned at `long` ("'x : long ⟶ B' given
    M ⟶ M×M: neither long ⟶ B nor a family I ⟶ long×B"), and with the positions at `long` the filter `below` reads
    `⊤` on no domain ("a leaf on demand ran with its domain unknown"). Its expected rows (count 500, join count 500
    and sum 12750, key `j` summing to `10j + 4500`) are the ones the unbounded `x3` checks below. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Rel.Lang.TestFrameScale

/-- `i ↦ i op n` -/
def sec (op : Obj.long × Obj.long ⟶ Obj.long) (n : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long :=
  pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ n) ≫ op
/-- the digits `0…9` -/
def D : Obj.one ⟶ Obj.long := {((), 0), ((), 1), ((), 2), ((), 3), ((), 4), ((), 5), ((), 6), ((), 7), ((), 8), ((), 9)}
/-- one more decimal digit: `10p + d` for each `p` of `g` and digit `d` -/
def digit (g : Obj.one ⟶ Obj.long) : Obj.one ⟶ Obj.long := pair g D ≫ pair (π₁ ≫ sec Row.times {((), 10)}) π₂ ≫ plus
def d2 : Obj.one ⟶ Obj.long := digit D
def d3 : Obj.one ⟶ Obj.long := digit d2
def d4 : Obj.one ⟶ Obj.long := digit d3
def d5 : Obj.one ⟶ Obj.long := digit d4
/-- the keys `0…49` -/
def k50 : Obj.long ⟶ Obj.long := ran (digit {((), 0), ((), 1), ((), 2), ((), 3), ((), 4)})
def y : Obj.long ⟶ Obj.long × Obj.long := ran d2 ≫ pair 𝟙 (succ 𝟙)

/-- the frame: position `i` of `g` holds `(i mod 100, i)` -/
def frame (g : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long × Obj.long := ran g ≫ pair (sec Row.mod {((), 100)}) 𝟙
def xf (U : Obj.long ⟶ Obj.long) (k : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ Obj.long × Obj.long) :
    Obj.long ⟶ Obj.long × Obj.long :=
  filterBy U (pull π₁ k) x
def j (U : Obj.long ⟶ Obj.long) (k : Obj.long ⟶ Obj.long) (y x : Obj.long ⟶ Obj.long × Obj.long) :
    Obj.long ⟶ (Obj.long × Obj.long) × (Obj.long × Obj.long) :=
  innerJoin U π₁ π₁ (xf U k x) y
def jSum (U : Obj.long ⟶ Obj.long) (k : Obj.long ⟶ Obj.long) (y x : Obj.long ⟶ Obj.long × Obj.long) :
    Obj.one ⟶ Obj.long :=
  summarize (L (j U k y x ≫ π₂ ≫ π₂) ≫ sum) (j U k y x)
def aggSum (U : Obj.long ⟶ Obj.long) (k : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ Obj.long × Obj.long) :
    Obj.long ⟶ Obj.long × Obj.long :=
  aggregate U π₁ (L (xf U k x ≫ π₂) ≫ sum) (xf U k x)
/-- the sum of the second column of a frame -/
def colSum (z : Obj.long ⟶ Obj.long × Obj.long) : Obj.one ⟶ Obj.long := summarize (L (z ≫ π₂) ≫ sum) z
/-- `c` holds a value at key 0, i.e. at multiples of 100: `fills` reads `100·(i div 100)` -/
def filled (x : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long :=
  fills 𝟙 (Row.dom x ≫ tot (Row.dom (x ≫ π₁ ≫ ({(0, 0)} : Obj.long ⟶ Obj.long)) ≫ x ≫ π₂)) ≫ [({((), 0)} : Obj.one ⟶ Obj.long), 𝟙]
/-- `q` is `x` one step later: row `i ≥ 100` meets `i − 99` of its key, so Σ (i − 99) = (n−100)(n−99)/2 -/
def ajSum (x : Obj.long ⟶ Obj.long × Obj.long) : Obj.one ⟶ Obj.long :=
  let a := aj 𝟙 π₁ π₂ π₁ π₂ x (x ≫ pair π₁ (π₂ ≫ succ 𝟙))
  summarize (L (a ≫ π₂ ≫ [({((), 0)} : Obj.one ⟶ Obj.long), π₂]) ≫ sum) a
/-- the running sum of `i`: `i(i+1)/2` -/
def tri : Obj.long ⟶ Obj.long := pair 𝟙 (succ 𝟙) ≫ Row.times ≫ sec Row.div {((), 2)}
def triangle (g : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long := ran g ≫ tri
def fillsE (g : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long := ran g ≫ sec Row.div {((), 100)} ≫ sec Row.times {((), 100)}
/-- sorted position `p` holds key `p div T`, row `p div T + 100·(p mod T)` -/
def sortE (g : Obj.one ⟶ Obj.long) (T : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  ran g ≫ pair (sec Row.div T) (pair (sec Row.mod T ≫ sec Row.times {((), 100)}) (sec Row.div T) ≫ plus)
/-- group `k` sums to `Tk + c` -/
def aggE (k : Obj.long ⟶ Obj.long) (T c : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  k ≫ pair 𝟙 (pair (sec Row.times T) ((⊤ : Obj.long ⟶ Obj.one) ≫ c) ≫ plus)

/-! n = 10³, T = 10, at the unbounded positions (`U = 𝟙`). -/

def x3 : Obj.long ⟶ Obj.long × Obj.long := frame d3
def cXf3 : Obj.one ⟶ Obj.long := count 𝟙 (xf 𝟙 k50 x3)
def cJ3 : Obj.one ⟶ Obj.long := count 𝟙 (j 𝟙 k50 y x3)
def sJ3 : Obj.one ⟶ Obj.long := jSum 𝟙 k50 y x3
def ag3 : Obj.long ⟶ Obj.long × Obj.long := aggSum 𝟙 k50 x3
def ag3E : Obj.long ⟶ Obj.long × Obj.long := aggE k50 {((), 10)} {((), 4500)}
-- `take`/`drop` of n/2 sum to h(h−1)/2 and the rest of n(n−1)/2; the window of 3 ending at `i` sums all three times
-- but rows 0, 1, n−2, n−1: 3n(n−1)/2 − 3n + 4
def t3 : Obj.one ⟶ Obj.long := colSum (Take 𝟙 {((), 500)} x3)
def dr3 : Obj.one ⟶ Obj.long := colSum (Drop 𝟙 {((), 500)} x3)
def r3 : Obj.one ⟶ Obj.long := summarize (L (rolling 𝟙 {((), 3)} (L (x3 ≫ π₂) ≫ sum) x3) ≫ sum)
  (rolling 𝟙 {((), 3)} (L (x3 ≫ π₂) ≫ sum) x3)
def ca3 : Obj.long ⟶ Obj.long := cumAgg 𝟙 (L (x3 ≫ π₂) ≫ sum) x3
def ca3E : Obj.long ⟶ Obj.long := triangle d3
def fi3 : Obj.long ⟶ Obj.long := filled x3
def fi3E : Obj.long ⟶ Obj.long := fillsE d3
def aj3 : Obj.one ⟶ Obj.long := ajSum x3
def tk3 : Obj.long ⟶ Obj.long × Obj.long := topK 𝟙 {((), 3)} π₂ x3
def sb3 : Obj.long ⟶ Obj.long × Obj.long := sortBy 𝟙 π₁ x3
def sb3E : Obj.long ⟶ Obj.long × Obj.long := sortE d3 {((), 10)}

#rel_compile prog

#guard (prog.cXf3.map Tab.toList).toOption == some [((), 500)]
#guard (prog.cJ3.map Tab.toList).toOption == some [((), 500)]
#guard (prog.sJ3.map Tab.toList).toOption == some [((), 12750)]
#guard (do pure ((← prog.ag3.map Tab.toList).isPerm (← prog.ag3E.map Tab.toList))).toOption == some true
#guard (prog.t3.map Tab.toList).toOption == some [((), 124750)]
#guard (prog.dr3.map Tab.toList).toOption == some [((), 374750)]
#guard (prog.r3.map Tab.toList).toOption == some [((), 1495504)]
#guard (do pure ((← prog.ca3.map Tab.toList).isPerm (← prog.ca3E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.fi3.map Tab.toList).isPerm (← prog.fi3E.map Tab.toList))).toOption == some true
#guard (prog.aj3.map Tab.toList).toOption == some [((), 405450)]
#guard (prog.tk3.map Tab.toList).toOption == some [(0, (99, 999)), (1, (98, 998)), (2, (97, 997))]
#guard (do pure ((← prog.sb3.map Tab.toList).isPerm (← prog.sb3E.map Tab.toList))).toOption == some true

end Rel.Lang.TestFrameScale
