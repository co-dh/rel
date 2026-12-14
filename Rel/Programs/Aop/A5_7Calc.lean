import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Lax squares of freyd §5.7 (`AOP/A5_7.lean`), as Lean declarations

The `laxNatural_*` and `recip_oplax` laws quantify over every relation and a relator variable, which Rel has not. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A A' B B' C C' : Obj}

/-- Freyd.Alg.comp_slides (05-datatypes.typ:844): two lax squares compose side by side. -/
theorem compSlides {Ta : A ⟶ A'} {Tb : B ⟶ B'} {Tc : C ⟶ C'} {X : A' ⟶ B'} {X' : A ⟶ B} {Y : B' ⟶ C'}
    {Y' : B ⟶ C} (hX : Ta ≫ X ≤ X' ≫ Tb) (hY : Tb ≫ Y ≤ Y' ≫ Tc) : Ta ≫ (X ≫ Y) ≤ (X' ≫ Y') ≫ Tc :=
  calc Ta ≫ (X ≫ Y) = (Ta ≫ X) ≫ Y := by rel_step [] rfl
    _ ≤ (X' ≫ Tb) ≫ Y := Core.Rel.comp_mono hX le_rfl
    _ = X' ≫ (Tb ≫ Y) := by rel_step [] rfl
    _ ≤ X' ≫ (Y' ≫ Tc) := Core.Rel.comp_mono le_rfl hY
    _ = (X' ≫ Y') ≫ Tc := by rel_step [] rfl

/-- Freyd.Alg.union_slides (05-datatypes.typ:804): lax squares on `X` and `Y` give one on `X ∪ Y`. -/
theorem unionSlides {Ta : A ⟶ A'} {Tb : B ⟶ B'} {X Y : A' ⟶ B'} {X' Y' : A ⟶ B} (hX : Ta ≫ X ≤ X' ≫ Tb)
    (hY : Ta ≫ Y ≤ Y' ≫ Tb) : Ta ≫ (X ⊔ Y) ≤ (X' ⊔ Y') ≫ Tb :=
  calc Ta ≫ (X ⊔ Y) = Ta ≫ X ⊔ Ta ≫ Y := Core.Rel.comp_union Ta X Y
    _ ≤ X' ≫ Tb ⊔ Y' ≫ Tb := sup_le_sup hX hY
    _ = (X' ⊔ Y') ≫ Tb := by rel_step [] (Core.Rel.union_comp X' Y' Tb)

end Rel.Programs.Aop
