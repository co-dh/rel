import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean.Compile
import Rel.Programs.Aop.A7_7_MSS
import Rel.Lang.Laws.AopA7_7_TakeWhile

/-! # The maximum segment sum

B&dM Ex 7.40, the maximum segment sum: the note diag/aop/07-optimisation.typ §mss (line 688), Lean AOP/A7_7_MSS.lean
`mss` (:106) and `mss_eq_scan` (:993). The numbers are signed, so a longer segment can sum to less: `oplus` cuts a
negative running sum back to 0, and an all-negative list has the empty segment's 0. -/

rel_module

namespace Rel.Programs.Mss
open Rel Rel.Prog Rel.Prelude

-- the elements and the sums are `Obj.long`, the object `sum` is stated at

/-- the note's `zero` -/
def zero : Obj.one ⟶ Obj.long := {((), 0)}
/-- the note's `segment = suffix prefix` -/
def segment : Obj.long.L ⟶ Obj.long.L := suffix ≫ «prefix»
/-- the specification, Lean `mss ≜ Λ(segment sum) est(≥)` -/
def mss : Obj.long.L ⟶ Obj.long := Λ (segment ≫ sum) ≫ est (· ≥ ·)

/-- the larger of 0 and a+b; `⊤ ≫ zero` is the note's `⊸ zero` -/
def oplus : Obj.long × Obj.long ⟶ Obj.long := Λ (⊤ ≫ zero ⊔ plus) ≫ est (· ≥ ·)
def g : Obj.long.L ⟶ Obj.long := ⦇zero, oplus⦈ʳ
/-- the head oplus the value the tail carries -/
def w : Obj.long × (Obj.long × Obj.long.P) ⟶ Obj.long := prod (𝟙 : Obj.long ⟶ Obj.long) π₁ ≫ oplus

/-- the largest over suffixes of the largest prefix sum -/
def shape : Obj.long.L ⟶ Obj.long := Λ suffix ≫ E (Λ («prefix» ≫ sum) ≫ est (· ≥ ·)) ≫ est (· ≥ ·)

/-- Companion (7.2.5b) p. 59, `mss = ⦇k⦈ π₂ est(≥)`'s first step: `segment = suffix prefix`, then the greatest over
suffixes of the greatest prefix sum (`estUnion`: absorption, union, `est` of `est`). -/
theorem mssShape : mss = shape := calc
  mss = Λ (segment ≫ sum) ≫ est (· ≥ ·) := by rel_step [mss] rfl
  _ = Λ (suffix ≫ «prefix» ≫ sum) ≫ est (· ≥ ·) := by rel_step [segment] rfl
  _ = Λ suffix ≫ E (Λ («prefix» ≫ sum) ≫ est (· ≥ ·)) ≫ est (· ≥ ·) := by
      rel_step [] (Rel.Programs.Aop.estUnion suffix («prefix» ≫ sum) _ lamSuffixEntire (lamLongEntire _) (lamLongEntire _)
        (lamLongEntire _) geqTrans prefixSumMax)
  _ = shape := by rel_step [shape] rfl
/-- `prefix sum` fused into the fold `⦇zero, ⊤zero ∪ plus⦈ʳ` -/
def fused : Obj.long.L ⟶ Obj.long := Λ suffix ≫ E (Λ ⦇zero, ⊤ ≫ zero ⊔ plus⦈ʳ ≫ est (· ≥ ·)) ≫ est (· ≥ ·)
/-- each suffix keeps the one value `g` -/
def greedy : Obj.long.L ⟶ Obj.long := Λ suffix ≫ E g ≫ est (· ≥ ·)
/-- the note's `k` (:844) as the fold's seed and step; the step's set is Lean's own `Λ(w ∪ π₂π₂∋)` (`k`, :756) -/
def scan : Obj.long.L ⟶ Obj.long := ⦇zero ≫ ⟨𝟙, τ⟩, ⟨w, Λ (w ⊔ π₂ ≫ π₂ ≫ elems ≫ ∋)⟩⦈ʳ ≫ π₂ ≫ est (· ≥ ·)

/-- Companion Exercise 7.40 p. 61, `mss = ⦇k⦈ π₂ est(≥)`'s last step (3) = (4) (`mss_eq_scan`, 07-optimisation.typ:682):
    `greedy = scan` with no premise, since `oplus` keeps `0` as a candidate and is a function although `plus` is
    partial; `safe ≫ greedy = safe ≫ scan` is its specialisation. -/
theorem greedyScan : greedy = scan := calc
  greedy = Λ suffix ≫ E g ≫ est (· ≥ ·) := by rel_step [greedy] rfl
  -- absorption: `Λ(S) E(X) = Λ(S X)`, `Λ suffix` entire
  _ = Λ (suffix ≫ g) ≫ est (· ≥ ·) := by rel_step [] (absorption suffix g lamSuffixEntire)
  -- the scan lemma (7.2.5f): `g = ⦇zero, oplus⦈ʳ` is simple and entire, `oplus` being an `est(≥)` of a set holding `0`
  _ = (⦇zero ≫ ⟨𝟙, τ⟩, ⟨w, Λ (w ⊔ π₂ ≫ π₂ ≫ elems ≫ ∋)⟩⦈ʳ ≫ π₂) ≫ est (· ≥ ·) := by
      rel_step [g, w] (scanLemma zero oplus (foldRSimple zero oplus (litOneSimple 0) (lamEstSimple _ _ geqAntisym))
        (foldREntire zero oplus (litOneEntire 0) (Rel.Programs.Aop.lamEstEntire _ _ (lamLongEntire _)
          (domSupEntire _ _ (topCompEntire _ (litOneEntire 0))) geqTrans geqTotal)))
  -- definition of `scan`
  _ = scan := by rel_step [scan] rfl

/-- Inputs keyed 0…4: [3,1,4,1,5], [2,0,7], [], [3,-4,2,-1,2], [-2,-1,-3] -/
def x : Obj.long ⟶ Obj.long.L := {(0, [3, 1, 4, 1, 5]), (1, [2, 0, 7]), (2, []), (3, [3, -4, 2, -1, 2]), (4, [-2, -1, -3])}
-- each step of the derivation on `x`, compared by value
def xMss : Obj.long ⟶ Obj.long := x ≫ mss
def xScan : Obj.long ⟶ Obj.long := x ≫ scan
def xShape : Obj.long ⟶ Obj.long := x ≫ shape
def xFused : Obj.long ⟶ Obj.long := x ≫ fused
def xGreedy : Obj.long ⟶ Obj.long := x ≫ greedy

/-- The 40 arrays over `{-2,-1,3}` of length at most 3, keyed 0…39: `Rel.Lang.TestMss` checks both ends on each -/
def small : Obj.long ⟶ Obj.long.L := {(0, []), (1, [-2]), (2, [-1]), (3, [3]), (4, [-2, -2]), (5, [-1, -2]), (6, [3, -2]), (7, [-2, -1]),
  (8, [-1, -1]), (9, [3, -1]), (10, [-2, 3]), (11, [-1, 3]), (12, [3, 3]), (13, [-2, -2, -2]),
  (14, [-1, -2, -2]), (15, [3, -2, -2]), (16, [-2, -1, -2]), (17, [-1, -1, -2]), (18, [3, -1, -2]),
  (19, [-2, 3, -2]), (20, [-1, 3, -2]), (21, [3, 3, -2]), (22, [-2, -2, -1]), (23, [-1, -2, -1]),
  (24, [3, -2, -1]), (25, [-2, -1, -1]), (26, [-1, -1, -1]), (27, [3, -1, -1]), (28, [-2, 3, -1]),
  (29, [-1, 3, -1]), (30, [3, 3, -1]), (31, [-2, -2, 3]), (32, [-1, -2, 3]), (33, [3, -2, 3]), (34, [-2, -1, 3]),
  (35, [-1, -1, 3]), (36, [3, -1, 3]), (37, [-2, 3, 3]), (38, [-1, 3, 3]), (39, [3, 3, 3])}
def smallMss : Obj.long ⟶ Obj.long := small ≫ mss
def smallScan : Obj.long ⟶ Obj.long := small ≫ scan

/-- Inputs over `{-9k, 5k, 10k, 15k}`, `k = ⌊2^63/20⌋`, as the old `A9`: a segment of each sums past Int64 (`5k+15k+15k`,
`10k+15k`, `15k+15k`), so `plus` fails in `scan`, `fused` and `greedy`, while `mss` and `shape` drop the sums that overflow -/
def y : Obj.long ⟶ Obj.long.L := {(0, [2305843009213693950, 6917529027641081850, 6917529027641081850]), (1, [4611686018427387900, 6917529027641081850, -4150517416584649110]), (2, [6917529027641081850, 6917529027641081850])}
def yMss : Obj.long ⟶ Obj.long := y ≫ mss
def yShape : Obj.long ⟶ Obj.long := y ≫ shape
def yScan : Obj.long ⟶ Obj.long := y ≫ scan
def yFused : Obj.long ⟶ Obj.long := y ≫ fused
def yGreedy : Obj.long ⟶ Obj.long := y ≫ greedy
/-- `safe` inputs over the same values: no segment sum passes Int64, and every step of the derivation agrees -/
def z : Obj.long ⟶ Obj.long.L := {(0, [4611686018427387900, -4150517416584649110, 6917529027641081850]), (1, [2305843009213693950, 4611686018427387900, -4150517416584649110, 2305843009213693950])}
def zMss : Obj.long ⟶ Obj.long := z ≫ mss
def zScan : Obj.long ⟶ Obj.long := z ≫ scan
def zFused : Obj.long ⟶ Obj.long := z ≫ fused
def zGreedy : Obj.long ⟶ Obj.long := z ≫ greedy

/--
error: #rel_compile: `Rel.Programs.Mss.yScan`: rel_program Rel.Programs.Mss.prog.try: yScan: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: #rel_compile: `Rel.Programs.Mss.yFused`: rel_program Rel.Programs.Mss.prog.try: yFused: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: #rel_compile: `Rel.Programs.Mss.yGreedy`: rel_program Rel.Programs.Mss.prog.try: yGreedy: plus: i64 overflow at plus(6917529027641081850, 6917529027641081850); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
warning: #rel_compile: no `Rel.Programs.Mss.segment.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true]
---
warning: #rel_compile: no `Rel.Programs.Mss.mss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.oplus.den`: simp leaves the run term's side with [Rel.Lang.estDen, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.g.den`: simp leaves the run term's side with [Rel.Lang.estDen, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.w.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Prod.snd, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.shape.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.fused.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.greedy.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.scan.den`: simp leaves the run term's side with [List.cons, List.nil, Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.xMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.xScan.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.xShape.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.xFused.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.xGreedy.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.smallMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.smallScan.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.yMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.yShape.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.zMss.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Bool.true, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.zScan.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Mss.zFused.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
---
warning: #rel_compile: no `Rel.Programs.Mss.zGreedy.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false, Rel.Lang.estDen, Rel.Lang.ordRelDen]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.xMss.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xScan.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xShape.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xFused.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xGreedy.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.yMss.map Tab.toList).toOption == some [(0, 9223372036854775800), (1, 6917529027641081850), (2, 6917529027641081850)]
#guard (prog.yShape.map Tab.toList).toOption == some [(0, 9223372036854775800), (1, 6917529027641081850), (2, 6917529027641081850)]
#guard (prog.zMss.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zScan.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zFused.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]
#guard (prog.zGreedy.map Tab.toList).toOption == some [(0, 7378697629483820640), (1, 6917529027641081850)]

/-- the lists every segment of which has a sum: `plus` overflows Int64 on none of them (`∀` along `segment°`) -/
def safe : Obj.long.L ⟶ Obj.long.L := all segment° (dom sum)

end Rel.Programs.Mss
