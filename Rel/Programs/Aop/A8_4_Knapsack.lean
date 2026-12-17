import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.KnapsackDen

rel_module

/-! # Laws of AOP §8.4 knapsack (`AOP/A8_4_Knapsack.lean`) as Lean declarations

The row holds for any `Q` (freyd's `Q = R ∩ (weight ≤ weight°)` on the items, `R = value ≥ value°`), so
`knap_sort_drop`, the same law at `R`, is `knapMonoDrop` at `R`. `knapLaws` is companion (8.4.1a) steps 2-3 at the
program `Rel/Programs/Knapsack.lean` runs. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Companion (8.4b) rows 2-3, the `[nil,π₂]` half (p.94), Freyd.Alg.RelSet.Knapsack.knap_mono_drop (08-thinning.typ): `⟨π₁ Q, π₂⟩ π₁ ⊑ π₁ Q`. -/
theorem knapMonoDrop (Q : A ⟶ A) : ⟨π₁ ≫ Q, π₂ (A := A) (B := B)⟩ ≫ π₁ ≤ π₁ ≫ Q :=
  calc ⟨π₁ ≫ Q, π₂ (A := A) (B := B)⟩ ≫ π₁ = dom (π₂ (A := A) (B := B)) ≫ (π₁ ≫ Q) := pairOutl _ _
    _ ≤ 𝟙 ≫ (π₁ ≫ Q) := Core.Rel.comp_mono inf_le_left le_rfl
    _ = π₁ ≫ Q := Relation.eq_comp

open Rel.Programs.knapsack in
/-- Companion (8.4.1a), knap_laws (p.95; B&dM p.206): the thinned fold refines the specification,
    `⦇[[] τ, cpr ⟨h₁,h₂⟩ merge(R) thinL(Q)]⦈ minL(R) ⊑ Λ(subseq within(w)) est(R)`: Theorem 8.2 with the body split
    (`knapThinning`), then cata-fusion (`foldDropFusion`, as `knapSpec`). The premises are the book's: `nil` and
    `snoc` keep the weight within (`hnil`, `hw`), `Q` a preorder and `R` a connected preorder, `snoc` monotonic
    on them (`hm`, `ho`). `leq Num.U` relates values in `range 0 60` only, so `hR1`, `hQ1`, `hc` are false over
    `Item.L` (a packing worth more than 60): as for `knapSpec`'s `hw`, the #guards of Knapsack.lean stay the check. -/
theorem knapLaws (hnil : (nil : Obj.one ⟶ Item.L) ≫ within = nil) (hw : snoc ≫ within = (within × 𝟙) ≫ snoc ≫ within)
    (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hR1 : 𝟙 ≤ R) (hR : R ≫ R ≤ R) (hc : ⊤ ≤ R ⊔ R°)
    (hm : (Q × 𝟙) ≫ snoc ≫ within ≤ snoc ≫ within ≫ Q) (ho : (R × 𝟙) ≤ snoc ≫ R ≫ snoc°) :
    (⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R : Item.L ⟶ Item.L) ≤ Λ (subseq ≫ within) ≫ est R :=
  calc (⦇nil ≫ τ ≫ elems, step⦈ ≫ setify ≫ est R : Item.L ⟶ Item.L) ≤ Λ ⦇nil, S⦈ ≫ est R :=
        knapThinning hnil hQ1 hQ hR1 hR hc hm ho
    _ = Λ (subseq ≫ within) ≫ est R := by rel_step [Rel.Programs.knapsack.S, subseq] (foldDropFusion hnil hw)

end Rel.Programs.Aop
