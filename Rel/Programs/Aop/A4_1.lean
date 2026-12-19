module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §4.1 (`AOP/A4_1.lean`) as Lean declarations -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D : Obj}

/-- Freyd.Alg.comp_inter_le (00-laws.typ:253): `R (S ∩ T) ⊑ R S ∩ R T`, composition is monotone in each meetand. -/
theorem compInterLe (R : A ⟶ B) (S T : B ⟶ C) : R ≫ (S ⊓ T) ≤ (R ≫ S) ⊓ (R ≫ T) :=
  calc R ≫ (S ⊓ T) = (R ≫ (S ⊓ T)) ⊓ (R ≫ (S ⊓ T)) := by rel_step [] (inf_idem (R ≫ (S ⊓ T)))
    _ ≤ (R ≫ S) ⊓ (R ≫ T) := inf_le_inf (Core.Rel.comp_mono le_rfl inf_le_left) (Core.Rel.comp_mono le_rfl inf_le_right)

end Rel.Programs.Aop
