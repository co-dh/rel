import Rel.Lang.TestFrameScale

rel_module

/-! Five analytics queries, each a pipeline of frame verbs, on GENERATED frames at the unbounded positions (the
    generator of `TestFrameScale`: `digit` applied k times to `D` is `0…10^(k+1)−1`), checked against closed forms
    in `T`, the rows per key. Each query takes its frame, so a size is an application (`Bench/FrameQuery.lean` runs
    Q4 at 10⁵). -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
  Rel.Lang.TestFrameScale

namespace Rel.Lang.TestFrameQuery

/-- Q1: keys < 50, the sum per key, the 3 keys of largest sum, as (key, sum); the frame is `TestFrameScale.frame` -/
def q1 (x : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long := topK 𝟙 {((), 3)} π₂ (aggSum 𝟙 k50 x)

/-- row i = (i mod 4, ((i div 4) mod 5, i)): two key columns and a value -/
def cells (P : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long × (Obj.long × Obj.long) :=
  ran P ≫ pair (sec Row.mod {((), 4)}) (pair (sec Row.div {((), 4)} ≫ sec Row.mod {((), 5)}) 𝟙)
/-- Q2: sum per (a, b), largest sum first -/
def q2 (x : Obj.long ⟶ Obj.long × (Obj.long × Obj.long)) : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long :=
  sortByDesc 𝟙 π₂ (aggregate 𝟙 (pair π₁ (π₂ ≫ π₁)) (L (x ≫ π₂ ≫ π₂) ≫ sum) x)
/-- T rows per `r = i mod 20 = a + 4b`, sum `Tr + c`; group `r` is position `r`, sorted `r = 19…0` -/
def q2E (T c : Obj.one ⟶ Obj.long) : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long :=
  ran (digit {((), 0), ((), 1)}) ≫ pair ((⊤ : Obj.long ⟶ Obj.one) ≫ {((), 19)}) 𝟙 ≫ minus ≫
    pair (pair (sec Row.mod {((), 4)}) (sec Row.div {((), 4)})) (pair (sec Row.times T) ((⊤ : Obj.long ⟶ Obj.one) ≫ c) ≫ plus)

/-- dimension row p < 100 = (p, (p mod 4, p div 50)): product, region, flag -/
def dim : Obj.long ⟶ Obj.long × (Obj.long × Obj.long) :=
  ran d2 ≫ pair 𝟙 (pair (sec Row.mod {((), 4)}) (sec Row.div {((), 50)}))
/-- sales joined to products, flag 0 only -/
def flag0 (x : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ (Obj.long × Obj.long) × (Obj.long × (Obj.long × Obj.long)) :=
  filterBy 𝟙 (Row.dom (π₂ ≫ π₂ ≫ π₂ ≫ ({(0, 0)} : Obj.long ⟶ Obj.long))) (innerJoin 𝟙 π₁ π₁ x dim)
/-- Q3: the sum of value per region over `flag0` -/
def q3 (x : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  aggregate 𝟙 (π₂ ≫ π₂ ≫ π₁) (L (flag0 x ≫ π₁ ≫ π₂) ≫ sum) (flag0 x)

/-- row i = (i mod 10, i div 10) -/
def ticks (P : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  ran P ≫ pair (sec Row.mod {((), 10)}) (sec Row.div {((), 10)})
/-- Q4: sorted by key, (key, running sum of the value within the key) -/
def q4 (x : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long :=
  pair (sortBy 𝟙 π₁ x ≫ π₁) (sumsBy (sortBy 𝟙 π₁ x ≫ π₁) (sortBy 𝟙 π₁ x ≫ π₂))
/-- T rows per key; sorted row p is (p div T, t = p mod T), running sum 0+…+t -/
def q4E (P T : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long × Obj.long := ran P ≫ pair (sec Row.div T) (sec Row.mod T ≫ tri)
/-- Q4': on `r` = Q4's frame, the last running sum of each key is the key's total (`take(-1) at(0)` is `last`) -/
def q4t (r : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ Obj.long × Obj.long := aggregate 𝟙 π₁ (L (r ≫ π₂) ≫ last) r
/-- each key `0…9` at position itself, its total `c` -/
def q4tE (c : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long × Obj.long := ran D ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ c)

/-- dimension keys 0…49 only: (p, p+1) -/
def dim50 : Obj.long ⟶ Obj.long × Obj.long := k50 ≫ pair 𝟙 (succ 𝟙)
def lj5 (x : Obj.long ⟶ Obj.long × Obj.long) : Obj.long ⟶ (Obj.long × Obj.long) × (Obj.one + (Obj.long × Obj.long)) :=
  leftJoin 𝟙 π₁ π₁ x dim50
/-- Q5: on `l` = `lj5`'s frame, (unmatched rows, sum of the dimension value over the matched rows) -/
def q5 (l : Obj.long ⟶ (Obj.long × Obj.long) × (Obj.one + (Obj.long × Obj.long))) : Obj.one ⟶ Obj.long × Obj.long :=
  pair (nulls 𝟙 π₂ l) (summarize (L (filterJust 𝟙 π₂ l ≫ π₂ ≫ inr° ≫ π₂) ≫ sum) (filterJust 𝟙 π₂ l))

/-! n = 10³ -/

-- T = 10: key k sums Tk + 50T(T−1) over T rows (increasing in k): 4990, 4980, 4970 for k = 49, 48, 47
def a1 : Obj.long ⟶ Obj.long × Obj.long := q1 (frame d3)
def a2 : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long := q2 (cells d3)
def a2E : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long := q2E {((), 50)} {((), 24500)}
-- region g: products p < 50, p ≡ g (4): 13,13,12,12 of them summing 312,325,288,300; T·Σp + |S|·50T(T−1)
def a3 : Obj.long ⟶ Obj.long × Obj.long := q3 (frame d3)
-- T = 100 rows per key
def a4 : Obj.long ⟶ Obj.long × Obj.long := q4 (ticks d3)
def a4E : Obj.long ⟶ Obj.long × Obj.long := q4E d3 {((), 100)}
def a4t : Obj.long ⟶ Obj.long × Obj.long := q4t a4
def a4tE : Obj.long ⟶ Obj.long × Obj.long := q4tE {((), 4950)}
-- keys ≥ 50 unmatched: 50T rows; matched rows sum T(1+…+50)
def a5 : Obj.one ⟶ Obj.long × Obj.long := q5 (lj5 (frame d3))

/-! n = 10⁴, the same closed forms -/

def b1 : Obj.long ⟶ Obj.long × Obj.long := q1 (frame d4)
def b2 : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long := q2 (cells d4)
def b2E : Obj.long ⟶ (Obj.long × Obj.long) × Obj.long := q2E {((), 500)} {((), 2495000)}
def b3 : Obj.long ⟶ Obj.long × Obj.long := q3 (frame d4)
def b4 : Obj.long ⟶ Obj.long × Obj.long := q4 (ticks d4)
def b4E : Obj.long ⟶ Obj.long × Obj.long := q4E d4 {((), 1000)}
-- T = 1000: each key's total 0+…+999
def b4t : Obj.long ⟶ Obj.long × Obj.long := q4t b4
def b4tE : Obj.long ⟶ Obj.long × Obj.long := q4tE {((), 499500)}
def b5 : Obj.one ⟶ Obj.long × Obj.long := q5 (lj5 (frame d4))

#rel_compile prog

#guard (prog.a1.map Tab.toList).toOption == some [(0, (49, 4990)), (1, (48, 4980)), (2, (47, 4970))]
#guard (do pure ((← prog.a2.map Tab.toList).isPerm (← prog.a2E.map Tab.toList))).toOption == some true
#guard (prog.a3.map Tab.toList).toOption == some [(0, (0, 61620)), (1, (1, 61750)), (2, (2, 56880)), (3, (3, 57000))]
#guard (do pure ((← prog.a4.map Tab.toList).isPerm (← prog.a4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.a4t.map Tab.toList).isPerm (← prog.a4tE.map Tab.toList))).toOption == some true
#guard (prog.a5.map Tab.toList).toOption == some [((), (500, 12750))]

#guard (prog.b1.map Tab.toList).toOption == some [(0, (49, 499900)), (1, (48, 499800)), (2, (47, 499700))]
#guard (do pure ((← prog.b2.map Tab.toList).isPerm (← prog.b2E.map Tab.toList))).toOption == some true
#guard (prog.b3.map Tab.toList).toOption == some [(0, (0, 6466200)), (1, (1, 6467500)), (2, (2, 5968800)), (3, (3, 5970000))]
#guard (do pure ((← prog.b4.map Tab.toList).isPerm (← prog.b4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.b4t.map Tab.toList).isPerm (← prog.b4tE.map Tab.toList))).toOption == some true
#guard (prog.b5.map Tab.toList).toOption == some [((), (5000, 127500))]

end Rel.Lang.TestFrameQuery
