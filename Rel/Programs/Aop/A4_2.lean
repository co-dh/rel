import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §4.2 (`AOP/A4_2.lean`) on maps, as Lean declarations

`simple_of_comp_id` (`R°R ⊑ 𝟙`) is `recipOfCompId` rewritten into its second premise, so it is not restated. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C : Obj}

/-- Freyd.Alg.recip_of_comp_id (04-relations.typ:16): `𝟙 ⊑ R S` and `S R ⊑ 𝟙` give `S = R°`. Each half is the
modular law on the unit `𝟙 ⊑ R S` (or its converse), then the counit `S R ⊑ 𝟙`. -/
theorem recipOfCompId {R : A ⟶ B} {S : B ⟶ A} (h1 : 𝟙 ≤ R ≫ S) (h2 : S ≫ R ≤ 𝟙) : S = R° :=
  calc S = R° := by
        rel_step [] (le_antisymm
          (calc S = S ≫ 𝟙 := by rel_step [] rfl
            _ ≤ S ≫ ((S° ⊓ R) ≫ R°) := Core.Rel.comp_mono le_rfl
                (calc 𝟙 ≤ (S° ≫ R°) ⊓ 𝟙 := le_inf (by rel_step [] h1) le_rfl
                  _ ≤ (S° ⊓ (𝟙 ≫ R°°)) ≫ R° := Core.Rel.modular S° R° 𝟙
                  _ = (S° ⊓ R) ≫ R° := by rel_step [] rfl)
            _ ≤ S ≫ (R ≫ R°) := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono inf_le_right le_rfl)
            _ = (S ≫ R) ≫ R° := by rel_step [] rfl
            _ ≤ 𝟙 ≫ R° := Core.Rel.comp_mono h2 le_rfl
            _ = R° := by rel_step [] rfl)
          (calc R° = R° ≫ 𝟙 := by rel_step [] rfl
            _ ≤ R° ≫ ((R ⊓ S°) ≫ S) := Core.Rel.comp_mono le_rfl
                (calc 𝟙 ≤ (R ≫ S) ⊓ 𝟙 := le_inf h1 le_rfl
                  _ ≤ (R ⊓ (𝟙 ≫ S°)) ≫ S := Core.Rel.modular R S 𝟙
                  _ = (R ⊓ S°) ≫ S := by rel_step [] rfl)
            _ ≤ R° ≫ (S° ≫ S) := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono inf_le_right le_rfl)
            _ = (R° ≫ S°) ≫ S := by rel_step [] rfl
            _ ≤ 𝟙 ≫ S := Core.Rel.comp_mono (by rel_step [] h2) le_rfl
            _ = S := by rel_step [] rfl))

/-- Freyd.Alg.recip_of_comp_id, the entire half: `𝟙 ⊑ R S` gives `dom(R) = 𝟙`. -/
theorem entireOfCompId {R : A ⟶ B} {S : B ⟶ A} (h : 𝟙 ≤ R ≫ S) : dom R = 𝟙 :=
  calc dom R = 𝟙 := by
        rel_step [] (le_antisymm inf_le_left
          (calc 𝟙 ≤ dom (R ≫ S) := ge_of_eq (Core.Rel.dom_eq_id_of_id_le h)
            _ ≤ dom R := Core.Rel.dom_comp_le R S))

/-- Freyd.Alg.simple_dist_inter_recip (00-laws.typ:79): a simple `g` distributes `· g°` over `∩`; `≥` is the
modular law, then `g° g ⊑ 𝟙`. -/
theorem simpleDistInterRecip {g : C ⟶ B} {X Y : A ⟶ B} (hg : simple g) : (X ⊓ Y) ≫ g° = X ≫ g° ⊓ Y ≫ g° :=
  calc (X ⊓ Y) ≫ g° = X ≫ g° ⊓ Y ≫ g° := by
        rel_step [] (le_antisymm
          (le_inf (Core.Rel.comp_mono inf_le_left le_rfl) (Core.Rel.comp_mono inf_le_right le_rfl))
          (calc X ≫ g° ⊓ Y ≫ g° ≤ (X ⊓ (Y ≫ g°) ≫ g°°) ≫ g° := Core.Rel.modular X g° (Y ≫ g°)
            _ = (X ⊓ Y ≫ (g° ≫ g)) ≫ g° := by rel_step [] rfl
            _ ≤ (X ⊓ Y ≫ 𝟙) ≫ g° := Core.Rel.comp_mono (inf_le_inf le_rfl (Core.Rel.comp_mono le_rfl hg)) le_rfl
            _ = (X ⊓ Y) ≫ g° := by rel_step [] rfl))

end Rel.Programs.Aop
