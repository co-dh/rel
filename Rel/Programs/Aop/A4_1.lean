import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA4_1

/-! # Laws of freyd §4.1 (`AOP/A4_1.lean`), in Rel (laws: `Rel/Lang/Laws/AopA4_1.lean`) -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA4_1 where
    theorem compInterLe(R : A ⟶ B, S : B ⟶ C, T : B ⟶ C) : R (S ∩ T) ⊑ (R S) ∩ (R T) by Rel.Lang.Tm.comp_inter_le_den  -- Freyd.Alg.comp_inter_le, 00-laws.typ:253
    lean theorem compInterLe' {α β γ : Type} (R : _root_.Rel α β) (S T : _root_.Rel β γ) :
        R ≫ (S ⊓ T) ≤ (R ≫ S) ⊓ (R ≫ T) := fun _ _ ⟨b, hr, hs, ht⟩ => ⟨⟨b, hr, hs⟩, ⟨b, hr, ht⟩⟩

end Rel.Programs
