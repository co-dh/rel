module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §6.1 (`AOP/A6_1_RelSet.lean`) as Lean declarations -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.RelSet.rprodMap_id_snd (07-optimisation.typ:1319): `(𝟙×Q) π₂ = π₂ Q`. -/
theorem rprodIdSnd (Q : A ⟶ B) : ((𝟙 : C ⟶ C) × Q) ≫ π₂ = π₂ ≫ Q :=
  calc ((𝟙 : C ⟶ C) × Q) ≫ π₂ = ⟨π₁, π₂ ≫ Q⟩ ≫ π₂ := by
        rel_step [] (Core.Rel.rpair_fst_eq_rprodMap Q)
    _ = π₂ ≫ Q := rpair_graph_snd _ _

end Rel.Programs.Aop
