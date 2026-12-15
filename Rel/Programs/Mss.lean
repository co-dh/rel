import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean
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
def mss : Obj.long.L ⟶ Obj.long := Λ (segment ≫ sum) ≫ elems ≫ est (· ≥ ·)

/-- the larger of 0 and a+b; `⊤ ≫ zero` is the note's `⊸ zero` -/
def oplus : Obj.long × Obj.long ⟶ Obj.long := Λ (⊤ ≫ zero ⊔ plus) ≫ elems ≫ est (· ≥ ·)
def g : Obj.long.L ⟶ Obj.long := ⦇zero, oplus⦈ʳ
/-- the head oplus the value the tail carries -/
def w : Obj.long × (Obj.long × Obj.long.P) ⟶ Obj.long := prod (𝟙 : Obj.long ⟶ Obj.long) π₁ ≫ oplus

/-- the largest over suffixes of the largest prefix sum -/
def shape : Obj.long.L ⟶ Obj.long := Λ suffix ≫ E (Λ («prefix» ≫ sum) ≫ elems ≫ est (· ≥ ·)) ≫ elems ≫ est (· ≥ ·)

/-- Companion (7.2.5b) p. 59, `mss = ⦇k⦈ π₂ est(≥)`'s first step: `segment = suffix prefix`, then the greatest over
suffixes of the greatest prefix sum (`estUnion`: absorption, union, `est` of `est`). -/
theorem mssShape : mss = shape := calc
  mss = Λ (segment ≫ sum) ≫ elems ≫ est (· ≥ ·) := by rel_step [mss] rfl
  _ = Λ (suffix ≫ «prefix» ≫ sum) ≫ elems ≫ est (· ≥ ·) := by rel_step [segment] rfl
  _ = Λ suffix ≫ E (Λ («prefix» ≫ sum) ≫ elems ≫ est (· ≥ ·)) ≫ elems ≫ est (· ≥ ·) := by
      rel_step [] (Rel.Programs.Aop.estUnion suffix («prefix» ≫ sum) _ lamSuffixEntire (lamLongEntire _) (lamLongEntire _)
        (lamLongEntire _) geqTrans prefixSumMax)
  _ = shape := by rel_step [shape] rfl
/-- `prefix sum` fused into the fold `⦇zero, ⊤zero ∪ plus⦈ʳ` -/
def fused : Obj.long.L ⟶ Obj.long := Λ suffix ≫ E (Λ ⦇zero, ⊤ ≫ zero ⊔ plus⦈ʳ ≫ elems ≫ est (· ≥ ·)) ≫ elems ≫ est (· ≥ ·)
/-- each suffix keeps the one value `g` -/
def greedy : Obj.long.L ⟶ Obj.long := Λ suffix ≫ E g ≫ elems ≫ est (· ≥ ·)
/-- the note's `k` (:844) as the fold's seed and step; the step's set is Lean's own `Λ(w ∪ π₂π₂∋)` (`k`, :756) -/
def scan : Obj.long.L ⟶ Obj.long := ⦇zero ≫ ⟨𝟙, τ⟩, ⟨w, Λ (w ⊔ π₂ ≫ π₂ ≫ elems ≫ ∋)⟩⦈ʳ ≫ π₂ ≫ elems ≫ est (· ≥ ·)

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

/--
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
-/
#guard_msgs in
#rel_compile prog

#guard (prog.xMss.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xScan.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xShape.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xFused.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]
#guard (prog.xGreedy.map Tab.toList).toOption == some [(0, 14), (1, 9), (2, 0), (3, 3), (4, 0)]

end Rel.Programs.Mss
