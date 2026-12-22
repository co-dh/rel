module public import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameJoinCalc @[expose] public section

rel_module

/-! Plan M3: the frame verbs on a GENERATED frame of `n` rows, row `i` = (`i mod 100`, `i`), built from `𝟙` and
    `mod`, checked against closed forms. With `T = n/100` rows per key, the rows of key `k < 50` are `i = k + 100t`,
    `t < T`, so the filter keeps `50T` rows, key `k`'s sum is `Tk + 100·T(T−1)/2`, and the join with
    `y : k ↦ (k, k+1)` keeps every kept row and sums its `k+1` to `T·(1+…+50) = 1275T`. Each pipeline row takes the
    generator `g` (the positions `0…n−1`) and the position universe `U`, so a size is an application to another
    argument (`Bench/FrameScale.lean` runs 10⁴ and 10⁵). The pipeline rows take the position object `P` as the
    library does, so the same rows run on a DECLARED position object `M = 0…49999` (`xM`, the old `frameScaleT3`). -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Rel.Lang.TestFrameScale

variable {P : Obj} [OfNat P.El 0]

/-- `i ↦ i op n` -/
def sec (op : P × P ⟶ P) (n : Obj.one ⟶ P) : P ⟶ P := pair 𝟙 ((⊤ : P ⟶ Obj.one) ≫ n) ≫ op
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
def xf (k : P ⟶ P) (x : Obj.long ⟶ P × P) : Obj.long ⟶ P × P := filterBy (pull π₁ k) x
def j (k : P ⟶ P) (y x : Obj.long ⟶ P × P) : Obj.long ⟶ (P × P) × (P × P) := innerJoin π₁ π₁ (xf k x) y
def jSum (k : P ⟶ P) (y x : Obj.long ⟶ P × P) : Obj.one ⟶ P := summarize (L (j k y x ≫ π₂ ≫ π₂) ≫ sum) (j k y x)
def aggSum (k : P ⟶ P) (x : Obj.long ⟶ P × P) : Obj.long ⟶ P × P := aggregate π₁ (L (xf k x ≫ π₂) ≫ sum) (xf k x)
/-- the sum of the second column of a frame -/
def colSum (z : P ⟶ P × P) : Obj.one ⟶ P := summarize (L (z ≫ π₂) ≫ sum) z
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
def aggE (k : P ⟶ P) (T c : Obj.one ⟶ P) : P ⟶ P × P := k ≫ pair 𝟙 (pair (sec Row.times T) ((⊤ : P ⟶ Obj.one) ≫ c) ≫ plus)

/-! n = 10³, T = 10, at the unbounded positions (`U = 𝟙`). -/

def x3 : Obj.long ⟶ Obj.long × Obj.long := frame d3
def cXf3 : Obj.one ⟶ Obj.long := count 𝟙 (xf k50 x3)
def cJ3 : Obj.one ⟶ Obj.long := count 𝟙 (j k50 y x3)
def sJ3 : Obj.one ⟶ Obj.long := jSum k50 y x3
def ag3 : Obj.long ⟶ Obj.long × Obj.long := aggSum k50 x3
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
def sb3 : Obj.long ⟶ Obj.long × Obj.long := sortBy π₁ x3
def sb3E : Obj.long ⟶ Obj.long × Obj.long := sortE d3 {((), 10)}

/-! n = 10³, T = 10 at the DECLARED position object `M`, holding the largest sum 49T + 50T(T−1) = 4990 and
    1275T = 12750; its universe bounds what `sec`'s `⊤` reads. -/

abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 49999
/-- `i div b = z`, at `z = 0` the test `i < b`: `dom(< b̂°)` reads `<` on M×M, |M|² pairs; `z` is an argument, as a
    literal at an object variable names no object -/
def under (z b : Obj.one ⟶ P) : P ⟶ P := Row.dom (sec Row.div b ≫ z°)
def zM : Obj.one ⟶ M := {((), 0)}
def xM : M ⟶ M × M := M.U ≫ under zM {((), 1000)} ≫ pair (sec Row.mod {((), 100)}) 𝟙
def yM : M ⟶ M × M := M.U ≫ under zM {((), 100)} ≫ pair 𝟙 (succ M.U)
/-- the frames renumbered to `Obj.long` positions, the rows the frame verbs number (`iasc`'s ranks) -/
def xL : Obj.long ⟶ M × M := asc (Row.dom xM) ≫ xM
def yL : Obj.long ⟶ M × M := asc (Row.dom yM) ≫ yM
def cXfM : Obj.one ⟶ Obj.long := count 𝟙 (xf (under zM {((), 50)}) xL)
def cJM : Obj.one ⟶ Obj.long := count 𝟙 (j (under zM {((), 50)}) yL xL)
def sJM : Obj.one ⟶ M := jSum (under zM {((), 50)}) yL xL
-- group `j` is key `j`: `(j, 10j + 4500)`
def agM : Obj.long ⟶ M × M := aggSum (under zM {((), 50)}) xL
def agME : M ⟶ M × M := M.U ≫ aggE (under zM {((), 50)}) {((), 10)} {((), 4500)}

end Rel.Lang.TestFrameScale
