import Rel.Programs.Prelude
import Rel.Lang.Laws.AopS2_50

/-! # Laws of freyd §2.5 (`Freyd/S2_50.lean`), in Rel

The theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopS2_50 where
    theorem interZero(R : A ⟶ B) : R ∩ 𝟘 = 𝟘 by Rel.Lang.Tm.inter_zero_den  -- Freyd.Alg.inter_zero, 00-laws.typ:180
    lean theorem interZero' {α β : Type} (R : _root_.Rel α β) : R ⊓ ⊥ = ⊥ := inf_bot_eq R

end Rel.Programs
