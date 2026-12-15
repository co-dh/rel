import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of AOP §8.4 knapsack (`AOP/A8_4_Knapsack.lean`) as Lean declarations

The row holds for any `Q` (freyd's `Q = R ∩ (weight ≤ weight°)` on the items, `R = value ≥ value°`), so
`knap_sort_drop`, the same law at `R`, is `knapMonoDrop` at `R`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Companion (8.4b) rows 2-3, the `[nil,π₂]` half (p.94), Freyd.Alg.RelSet.Knapsack.knap_mono_drop (08-thinning.typ): `⟨π₁ Q, π₂⟩ π₁ ⊑ π₁ Q`. -/
theorem knapMonoDrop (Q : A ⟶ A) : ⟨π₁ ≫ Q, π₂ (A := A) (B := B)⟩ ≫ π₁ ≤ π₁ ≫ Q :=
  calc ⟨π₁ ≫ Q, π₂ (A := A) (B := B)⟩ ≫ π₁ = dom (π₂ (A := A) (B := B)) ≫ (π₁ ≫ Q) := pairOutl _ _
    _ ≤ 𝟙 ≫ (π₁ ≫ Q) := Core.Rel.comp_mono inf_le_left le_rfl
    _ = π₁ ≫ Q := Relation.eq_comp

end Rel.Programs.Aop
