import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

/-! # The 0/1 knapsack

B&dM §8.4, the 0/1 knapsack (diag/aop/08-thinning.typ, "The knapsack problem"; companion §8.4, pp.95-96): among the
subsequences of the items whose total weight is within the capacity, one of greatest total value. -/

rel_module

namespace Rel.Programs.knapsack
open Rel Rel.Prog Rel.Prelude

/-- values, weights and their totals, which `sum` adds -/
abbrev Num : Obj := Obj.long
def Num.U : Num ⟶ Num := range 0 60
/-- an item (value, weight) -/
abbrev Item : Obj := Num × Num
/-- the instances, each its own items -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 3
abbrev K.a : K.El := 0
abbrev K.b : K.El := 1
abbrev K.c : K.El := 2
abbrev K.d : K.El := 3

/-- The items; a is the note's run (08-thinning.typ:750), d has two best packings. Λ lists each instance's items
    ascending, so a holds them in the reverse of the note's order. -/
def X : K ⟶ Item.L := Λ ({(K.a, (6, 5)), (K.a, (5, 4)), (K.a, (4, 6)), (K.a, (3, 3)), (K.b, (7, 4)), (K.b, (2, 2)),
  (K.b, (9, 8)), (K.c, (1, 9)), (K.d, (5, 5)), (K.d, (5, 6)), (K.d, (5, 4))} : K ⟶ Item) ≫ elems
/-- the capacity -/
def w : Num ⟶ Num := {(10, 10)}

/-- value ≜ sum L(val): the total value of a packing -/
def value : Item.L ⟶ Num := L π₁ ≫ sum
/-- weight ≜ sum L(wt): its total weight -/
def weight : Item.L ⟶ Num := L π₂ ≫ sum
/-- within(w): the packing weighs at most w -/
def within : Item.L ⟶ Item.L := dom (weight ≫ leq Num.U ≫ w°)

/-- knap-defn: R, more valuable -/
def R : Item.L ⟶ Item.L := value ≫ (leq Num.U)° ≫ value°
/-- knap-defn: Q(val,wt), more valuable and lighter -/
def Q : Item.L ⟶ Item.L := R ⊓ weight ≫ leq Num.U ≫ weight°

/-- The specification, the right side of companion (8.4.1a) (p.95; B&dM p.206): Λ(subseq within(w)) est(R). -/
def s : K ⟶ Item.L := Λ (X ≫ subseq ≫ within) ≫ est R

/-- At each item, keep it if the packing still fits, or drop it: the algebra [nil,cons] within(w) ∪ [nil,π₂] of
    (8.4.1a)'s first step, on arrays built by snoc. -/
def S : Item.L × Item ⟶ Item.L := snoc ≫ within ⊔ π₁
/-- (8.4.1a) step 1 by fusion: the specification as a fold, est(R) after it -/
def p : K ⟶ Item.L := Λ (X ≫ ⦇nil, S⦈) ≫ est R

/-- cpr(ps, a) = [(p, a) ∣ p ← ps]. A loop, not a fold: its step reads the item a, which no constant seed carries. -/
def cpr : Item.L.L × Item ⟶ (Item.L × Item).L :=
  ⟨⟨nil, π₂⟩, π₁⟩ ≫ loop ⟨⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩⟩ ≫ snoc, π₁ ≫ π₂⟩ ≫ π₁
/-- h₁ of (8.4.2a): each kept packing extended by the item, those within the capacity -/
def h₁ : (Item.L × Item).L ⟶ Item.L.L := L snoc ≫ filter within
/-- h₂ of (8.4.2a): each kept packing without the item -/
def h₂ : (Item.L × Item).L ⟶ Item.L.L := L π₁
/-- the fold's step of companion (8.4.2a) (p.95): cpr ⟨h₁,h₂⟩ merge(R) thinL(Q(val,wt)) -/
def step : Item.L.L × Item ⟶ Item.L.L := cpr ≫ ⟨h₁, h₂⟩ ≫ merge R ≫ thinL Q
/-- The derived program, the left side of companion (8.4.1a) (p.95; B&dM p.206):
    ⦇[[] τ, cpr ⟨h₁,h₂⟩ merge(R) thinL(Q(val,wt))]⦈ minL(R); minL(R) is est(R) of the thinned array's set, which `estList` runs on the array. -/
def knap : K ⟶ Item.L := X ≫ ⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R

/-- the two sides of (8.4.1a) step 1, subseq within(w) = ⦇([nil,cons] within(w)) ∪ [nil,π₂]⦈, on X -/
def specFold : K ⟶ Item.L := X ≫ ⦇nil, S⦈
def specSeq : K ⟶ Item.L := X ≫ subseq ≫ within

-- the den simp set closes neither the sum, the list append nor the loop these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.knapsack.X.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.value.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.weight.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.within.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Obj.prod, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.R.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.Q.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Obj.prod, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.s.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.S.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.p.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.cpr.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Prod.mk, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.knapsack.h₁.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, List.filter, Decidable.decide, Rel.Lang.inDom, Rel.Lang.sumAt, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Programs.knapsack.step.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, List.filter, Decidable.decide, Rel.Lang.inDom, Rel.Lang.sumAt, Classical.propDecidable, List.merge, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl, Rel.Rep.thinLDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.knap.den`: simp leaves the run term's side with [List.nil, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.filter, Decidable.decide, Rel.Lang.inDom, Rel.Lang.sumAt, Classical.propDecidable, List.merge, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl, Rel.Rep.thinLDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.specFold.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.specSeq.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt]
-/
#guard_msgs in
#rel_compile prog

/-- **knap_spec**, companion (8.4.1a) step 1 (knap-laws, p.95; B&dM p.206), cata-fusion with the weights non-negative:
    `Λ(subseq within(w)) est(R) = Λ⦇nil, S⦈ est(R)`, `s = p`. The book's premises, point-free: the empty packing fits (`nil within = nil`, true as
    `w ≥ 0`) and a packing that fits extends one that fits (`snoc within = (within × 𝟙) snoc within`, the book's
    "weights non-negative"). `Num` is a signed `long`, so `hw` is false over the type and the #guard below stays. -/
theorem knapSpec (hnil : (nil : Obj.one ⟶ Item.L) ≫ within = nil)
    (hw : snoc ≫ within = (within × 𝟙) ≫ snoc ≫ within) : s = p :=
  calc s = p := by rel_step [s, p] (foldDropFusion hnil hw)

#guard prog.specFold.map Tab.toList == prog.specSeq.map Tab.toList
-- (8.4.1a) steps 2-3, Theorem 8.2 (`Core.InitialAlgebra.thinningList`) and (8.4.2a): no calc, the prelude's `merge`,
-- `thinL`, `filter`, `est` carry no `Core.Sorting` instance ((8.6)-(8.10)) and `cpr` no `Core.ListCp` ((8.11))
#guard prog.p.map Tab.toList == prog.s.map Tab.toList
#guard (do let a ← prog.knap; let b ← prog.s; pure (a.toList.all b.toList.contains)) == .ok true
#guard prog.s.map Tab.toList == .ok [(K.a, [(5, 4), (6, 5)]), (K.b, [(2, 2), (9, 8)]), (K.c, [(1, 9)]),
  (K.d, [(5, 4), (5, 5)]), (K.d, [(5, 4), (5, 6)])]
#guard prog.knap.map Tab.toList == .ok [(K.a, [(5, 4), (6, 5)]), (K.b, [(2, 2), (9, 8)]), (K.c, [(1, 9)]),
  (K.d, [(5, 4), (5, 5)])]

end Rel.Programs.knapsack
