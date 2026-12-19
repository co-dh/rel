module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §4.2 (`AOP/A4_2.lean`) on maps, as Lean declarations

`simple_of_comp_id` (`R°R ⊑ 𝟙`) is `recipOfCompId` rewritten into its second premise, so it is not restated. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C : Obj}

/-- The half of companion Proposition 4.1, p.15 (Freyd.Alg.recip_of_comp_id) both directions share: the unit
`𝟙 ⊑ R S` and the counit `S R ⊑ 𝟙` give `R° ⊑ S`, by the modular law on the unit, then the counit. -/
theorem recipLeOfCompId {R : A ⟶ B} {S : B ⟶ A} (h1 : 𝟙 ≤ R ≫ S) (h2 : S ≫ R ≤ 𝟙) : R° ≤ S :=
  calc R° ≤ R° ≫ ((R ≫ S) ⊓ 𝟙) := by rel_step [] (Core.Rel.comp_mono (le_refl R°) (le_inf h1 le_rfl))
    _ ≤ R° ≫ ((R ⊓ S°) ≫ S) := by rel_step [] (Core.Rel.comp_mono (le_refl R°) (Core.Rel.modular R S 𝟙))
    _ ≤ R° ≫ (S° ≫ S) := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono inf_le_right le_rfl)
    _ ≤ S := by rel_step [] (Core.Rel.comp_mono (Core.Rel.recip_mono h2) (le_refl S))

/-- Companion Proposition 4.1, p.15 (Freyd.Alg.recip_of_comp_id): `𝟙 ⊑ R S` and `S R ⊑ 𝟙` give `S = R°`: `S` is
below `R°` (the conversed premises) and above it, so it is their meet. -/
theorem recipOfCompId {R : A ⟶ B} {S : B ⟶ A} (h1 : 𝟙 ≤ R ≫ S) (h2 : S ≫ R ≤ 𝟙) : S = R° :=
  calc S = S ⊓ R° := by rel_step [] (inf_of_le_left (recipLeOfCompId (R := S°) (S := R°) (by rel_step [] h1)
        (by rel_step [] h2)))
    _ = R° := inf_of_le_right (recipLeOfCompId h1 h2)

/-- `𝟙 ⊑ R S` gives `𝟙 ⊑ dom(R)`: `dom(R S) = 𝟙` and `dom(R S) ⊑ dom(R)`. -/
theorem idLeDomOfCompId {R : A ⟶ B} {S : B ⟶ A} (h : 𝟙 ≤ R ≫ S) : 𝟙 ≤ dom R :=
  calc 𝟙 ≤ dom (R ≫ S) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_eq_id_of_id_le (C := Core.RelObj) h)
    _ ≤ dom R := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_le (C := Core.RelObj) R S)

/-- Companion Proposition 4.1, p.15 (Freyd.Alg.recip_of_comp_id), the entire half: `𝟙 ⊑ R S` gives `dom(R) = 𝟙`, as `dom(R) ⊑ 𝟙` and `𝟙 ⊑ dom(R)`. -/
theorem entireOfCompId {R : A ⟶ B} {S : B ⟶ A} (h : 𝟙 ≤ R ≫ S) : dom R = 𝟙 :=
  calc dom R = 𝟙 ⊓ dom R := by rel_step [] (inf_of_le_right (b := dom R) inf_le_left)
    _ = 𝟙 := inf_of_le_left (idLeDomOfCompId h)

/-- `≥` of Freyd.Alg.simple_dist_inter_recip: the modular law, then `g° g ⊑ 𝟙`. -/
theorem simpleDistInterRecipGe {g : C ⟶ B} {X Y : A ⟶ B} (hg : simple g) : X ≫ g° ⊓ Y ≫ g° ≤ (X ⊓ Y) ≫ g° :=
  calc X ≫ g° ⊓ Y ≫ g° ≤ (X ⊓ (Y ≫ g°) ≫ g°°) ≫ g° := Core.Rel.modular X g° (Y ≫ g°)
    _ ≤ (X ⊓ Y) ≫ g° := by
        rel_step [] (Core.Rel.comp_mono (inf_le_inf (le_refl X) (Core.Rel.comp_mono (le_refl Y) hg)) (le_refl g°))

/-- Companion (0.1a) row 14, p.2 (Freyd.Alg.simple_dist_inter_recip): a simple `g` distributes `· g°` over `∩`; `⊑` is monotonicity,
`⊒` is `simpleDistInterRecipGe`. -/
theorem simpleDistInterRecip {g : C ⟶ B} {X Y : A ⟶ B} (hg : simple g) : (X ⊓ Y) ≫ g° = X ≫ g° ⊓ Y ≫ g° :=
  calc (X ⊓ Y) ≫ g° = (X ⊓ Y) ≫ g° ⊓ (X ≫ g° ⊓ Y ≫ g°) := by
        rel_step [] (inf_of_le_left (a := (X ⊓ Y) ≫ g°) (le_inf (Core.Rel.comp_mono inf_le_left le_rfl)
          (Core.Rel.comp_mono inf_le_right le_rfl)))
    _ = X ≫ g° ⊓ Y ≫ g° := inf_of_le_right (simpleDistInterRecipGe hg)

end Rel.Programs.Aop

