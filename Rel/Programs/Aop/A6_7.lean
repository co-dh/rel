module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Closure laws of freyd §6.7 (`AOP/A6_7.lean`), as Lean declarations

`R∗` is Mathlib's `kstar` of the Kleene algebra of endo-relations (`Rel.Core.Fix`), `μX : 𝟙 ∪ R X`.

Not ported:
- id_le_star (06-recursive.typ:495), le_star (504), star_trans (519): Mathlib's `one_le_kstar`, `le_kstar`,
  `kstar_mul_kstar`, hooked in Laws/Prog.
- theta_zero_left (586), theta_zero_right (595): `θ` is a `μ` of a Lean function `fun X => …`, with `−` outside the
  `rel_module` vocabulary; defined and proved as `Rel.Core.Rel.theta`, `theta_zero_left`, `theta_zero_right` in
  `Rel/Core/Fix.lean`.
- Λ_star (540): `Λ` is partial, so the row carries a domain premise read pointwise; proved as `Rel.Lang.lam_star` in
  `Rel/Lang/Laws/AopA6_7.lean`.
- starCstar (`star(𝟙, R) = R∗`): the row is now defined as the closure, `Rel.Prog.Row.star T ≜ T∗`.
- Tm.star_den (the den of the row `star`): `Rel.Lang.Prim.den_star` with `Rel.Core.Rel.kstar_def`.
- star_simulation_by_fusion (10-appendix.typ:471): the statement is `starSimulation`'s.
- star_div_prefixed (06-recursive.typ:515) and the division premise of the old `starSimulation`: steps of freyd's
  division proofs; `starTrans` is Mathlib's, `starSimulation` is proved below without division. -/

open Rel Rel.Prog Rel.Prelude
open scoped Computability

namespace Rel.Programs.Aop

variable {A D E : Obj}

/-- Freyd.Alg.preorder_prefixed (06-recursive.typ:527). -/
theorem preorderPrefixed (R0 R1 : A ⟶ A) (h1 : 𝟙 ≤ R1) (h2 : R1 ≫ R1 ≤ R1) (h3 : R0 ≤ R1) : 𝟙 ⊔ R0 ≫ R1 ≤ R1 :=
  calc 𝟙 ⊔ R0 ≫ R1 ≤ 𝟙 ⊔ R1 ≫ R1 := sup_le_sup le_rfl (Core.Rel.comp_mono h3 le_rfl)
    _ ≤ R1 := sup_le h1 h2

/-- Freyd.Alg.comp_star_body_le (10-appendix.typ:470). -/
theorem compStarBodyLe (R0 R3 : E ⟶ E) (R1 : D ⟶ E) (R2 : D ⟶ D) (h1 : R1 ≫ R0 ≤ R2 ≫ R1) :
    R1 ≫ (𝟙 ⊔ R0 ≫ R3) ≤ R1 ⊔ R2 ≫ R1 ≫ R3 :=
  calc R1 ≫ (𝟙 ⊔ R0 ≫ R3) = R1 ≫ 𝟙 ⊔ R1 ≫ R0 ≫ R3 := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) R1 𝟙 (R0 ≫ R3))
    _ = R1 ⊔ (R1 ≫ R0) ≫ R3 := by rel_step [] (Relation.comp_eq (r := R1))
    _ ≤ R1 ⊔ (R2 ≫ R1) ≫ R3 := sup_le_sup le_rfl (Core.Rel.comp_mono h1 le_rfl)
    _ = R1 ⊔ R2 ≫ R1 ≫ R3 := by rel_step [] (Relation.comp_assoc R2 R1 R3)

/-- Freyd.Alg.star_le_of_preorder (06-recursive.typ:531). -/
theorem starLeOfPreorder (R X : A ⟶ A) (h1 : 𝟙 ≤ X) (h2 : X ≫ X ≤ X) (h3 : R ≤ X) : R∗ ≤ X :=
  calc R∗ ≤ X∗ := kstar_mono h3
    _ ≤ X := kstar_le_of_mul_le_left h1 h2

/-- companion (9.2.1f) `star-step-calc` (p.118), Freyd.Alg.star_simulation_step: one more `A` after `C∗ B` is
    absorbed. -/
theorem starSimulationStep (A' : E ⟶ E) (B : D ⟶ E) (C : D ⟶ D) (h : B ≫ A' ≤ C ≫ B) : (C∗ ≫ B) ≫ A' ≤ C∗ ≫ B :=
  calc (C∗ ≫ B) ≫ A'
    -- B A ⊑ C B
    _ ≤ (C∗ ≫ C) ≫ B := by rel_step [] h
    -- C∗ C ⊑ C∗
    _ ≤ C∗ ≫ B := Core.Rel.comp_mono kstar_mul_le_kstar le_rfl

/-- companion (9.2.1g) `comp-star-calc` (p.118), Freyd.Alg.star_simulation: `C∗` simulates `A∗` when `C` simulates
    `A`; `C∗ B` is a prefixed point of `Z ↦ B ∪ Z A`, whose least fixed point is `B A∗`. -/
theorem starSimulation (A' : E ⟶ E) (B : D ⟶ E) (C : D ⟶ D) (h : B ≫ A' ≤ C ≫ B) : B ≫ A'∗ ≤ C∗ ≫ B :=
  calc B ≫ A'∗
    -- (6.7.1c) B A∗ = (μX : B ∪ X A)
    _ = Core.Rel.mu (fun Z => B ⊔ Z ≫ A') := Core.Rel.compKstarEqMu A' B
    -- B A ⊑ C B ⟹ B ∪ C∗ B A ⊑ C∗ B
    _ ≤ C∗ ≫ B := Core.Rel.mu_le (sup_le (leIdComp one_le_kstar B) (starSimulationStep A' B C h))

end Rel.Programs.Aop

