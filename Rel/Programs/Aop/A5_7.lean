module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Lax squares of freyd §5.7 (`AOP/A5_7.lean`), as Lean declarations

The `laxNatural_*` and `recip_oplax` laws quantify over every relation and a relator variable, which Rel has not. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A A' B B' C C' : Obj}

/-- Companion (5.7c) row 8, p.30 (Freyd.Alg.comp_slides): `RA X ⊑ X' RB` and `RB Y ⊑ Y' RC` give
`RA (X Y) ⊑ (X' Y') RC`, one step per square. -/
theorem compSlides {Ta : A ⟶ A'} {Tb : B ⟶ B'} {Tc : C ⟶ C'} {X : A' ⟶ B'} {X' : A ⟶ B} {Y : B' ⟶ C'}
    {Y' : B ⟶ C} (hX : Ta ≫ X ≤ X' ≫ Tb) (hY : Tb ≫ Y ≤ Y' ≫ Tc) : Ta ≫ (X ≫ Y) ≤ (X' ≫ Y') ≫ Tc :=
  calc Ta ≫ (X ≫ Y) ≤ X' ≫ (Tb ≫ Y) := by rel_step [] (Core.Rel.comp_mono hX (le_refl Y))
    _ ≤ (X' ≫ Y') ≫ Tc := by rel_step [] (Core.Rel.comp_mono (le_refl X') hY)

/-- Companion (5.7c) row 3, p.30 (Freyd.Alg.union_slides): lax squares on `X` and `Y` give one on `X ∪ Y`. -/
theorem unionSlides {Ta : A ⟶ A'} {Tb : B ⟶ B'} {X Y : A' ⟶ B'} {X' Y' : A ⟶ B} (hX : Ta ≫ X ≤ X' ≫ Tb)
    (hY : Ta ≫ Y ≤ Y' ≫ Tb) : Ta ≫ (X ⊔ Y) ≤ (X' ⊔ Y') ≫ Tb :=
  calc Ta ≫ (X ⊔ Y) = Ta ≫ X ⊔ Ta ≫ Y := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) Ta X Y)
    _ ≤ X' ≫ Tb ⊔ Y' ≫ Tb := sup_le_sup hX hY
    _ = (X' ⊔ Y') ≫ Tb := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) X' Y' Tb)

end Rel.Programs.Aop

