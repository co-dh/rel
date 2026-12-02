module

public import Rel.Lang.Den

public section

/-! The Prelude's laws of the allegory primitives (composition, `∩`, `𝟙`), read on `Tm.den`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- `R ∩ S ⊑ R`. -/
theorem Tm.meetLe_den {A B : Obj} {R S : Tm A B} (ρ : Val) : Core.Rel.le (Tm.den ρ (R.meet S)) (Tm.den ρ R) :=
  Core.Rel.inter_le_left _ _

/-- `R ∩ S = S ∩ R`. -/
theorem Tm.meetComm_den {A B : Obj} {R S : Tm A B} (ρ : Val) : Tm.den ρ (R.meet S) = Tm.den ρ (S.meet R) :=
  Core.Rel.ext fun _ _ => and_comm

/-- `R ⊑ S ⟹ T R ⊑ T S`. -/
theorem Tm.compMono_den {A B C : Obj} {T : Tm A B} {R S : Tm B C} (ρ : Val) (h : R.den ρ ⊑ S.den ρ) :
    Core.Rel.le (Tm.den ρ (T.comp R)) (Tm.den ρ (T.comp S)) :=
  Core.Rel.le_iff.2 fun a c ⟨b, h₁, h₂⟩ => ⟨b, h₁, Core.Rel.le_iff.1 h b c h₂⟩

/-- `X 𝟙 = 𝟙 X`. -/
theorem Tm.idComm_den {A B : Obj} {X : Tm A B} (ρ : Val) : Tm.den ρ (X.comp .id) = Tm.den ρ (Tm.id.comp X) := by
  simp only [Tm.den, Core.Rel.comp_id, Core.Rel.id_comp]

end Rel.Lang
