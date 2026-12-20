module public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean @[expose] public section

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
def X : K ⟶ Item.L := K.U ≫ Λ ({(K.a, (6, 5)), (K.a, (5, 4)), (K.a, (4, 6)), (K.a, (3, 3)), (K.b, (7, 4)), (K.b, (2, 2)),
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
def s : K ⟶ Item.L := K.U ≫ Λ (X ≫ subseq ≫ within) ≫ est R

/-- At each item, keep it if the packing still fits, or drop it: the algebra [nil,cons] within(w) ∪ [nil,π₂] of
    (8.4.1a)'s first step, on arrays built by snoc. -/
def S : Item.L × Item ⟶ Item.L := snoc ≫ within ⊔ π₁
/-- (8.4.1a) step 1 by fusion: the specification as a fold, est(R) after it -/
def p : K ⟶ Item.L := K.U ≫ Λ (X ≫ ⦇nil, S⦈) ≫ est R

/-- h₁ of (8.4.2a): each kept packing extended by the item, those within the capacity -/
def h₁ : (Item.L × Item).L ⟶ Item.L.L := L snoc ≫ filter within
/-- h₂ of (8.4.2a): each kept packing without the item -/
def h₂ : (Item.L × Item).L ⟶ Item.L.L := L π₁
/-- the fold's step of companion (8.4.2a) (p.95): cpl ⟨h₁,h₂⟩ merge(R) thinL(Q(val,wt)) -/
def step : Item.L.L × Item ⟶ Item.L.L := cpl ≫ ⟨h₁, h₂⟩ ≫ merge R ≫ thinL Q
/-- The packings kept after the whole input, companion's `kept` (p.95): ⦇[[] τ, cpl ⟨h₁,h₂⟩ merge(R) thinL(Q(val,wt))]⦈ -/
def kept : K ⟶ Item.L.L := X ≫ ⦇nil ≫ τ ≫ elems, step⦈
/-- The derived program, the left side of companion (8.4.1a) (p.95; B&dM p.206): kept minL(R); minL(R) is est(R) of
    the thinned array's set, which `estList` runs on the array. -/
def knap : K ⟶ Item.L := kept ≫ setify ≫ est R

/-- the two sides of (8.4.1a) step 1, subseq within(w) = ⦇([nil,cons] within(w)) ∪ [nil,π₂]⦈, on X -/
def specFold : K ⟶ Item.L := X ≫ ⦇nil, S⦈
def specSeq : K ⟶ Item.L := X ≫ subseq ≫ within

end Rel.Programs.knapsack
