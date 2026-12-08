module

public import Rel.Lang.Den

public section

/-! The Prelude's laws of the allegory primitives (composition, `∩`, `𝟙`), read on `Tm.den`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `R ∩ S ≤ R`. -/
theorem Tm.meetLe_den {A B : Obj} {R S : Tm A B} (ρ : Val) : LE.le (Tm.den ρ (R.meet S)) (Tm.den ρ R) :=
  inf_le_left

/-- `R ∩ S = S ∩ R`. -/
theorem Tm.meetComm_den {A B : Obj} {R S : Tm A B} (ρ : Val) : Tm.den ρ (R.meet S) = Tm.den ρ (S.meet R) :=
  Core.Rel.ext fun _ _ => and_comm

/-- `R ≤ S ⟹ T R ≤ T S`. -/
theorem Tm.compMono_den {A B C : Obj} {T : Tm A B} {R S : Tm B C} (ρ : Val) (h : R.den ρ ≤ S.den ρ) :
    LE.le (Tm.den ρ (T.comp R)) (Tm.den ρ (T.comp S)) :=
  comp_le' (_root_.le_refl _) h

/-- `X 𝟙 = 𝟙 X`. -/
theorem Tm.idComm_den {A B : Obj} {X : Tm A B} (ρ : Val) : Tm.den ρ (X.comp .id) = Tm.den ρ (Tm.id.comp X) := by
  simp only [Tm.den, Relation.comp_eq, Relation.eq_comp]

/-- `R ≤ S ⟹ R ∩ S = R`. -/
theorem Tm.meet_of_le_den {A B : Obj} {R S : Tm A B} (ρ : Val) (h : R.den ρ ≤ S.den ρ) :
    Tm.den ρ (R.meet S) = Tm.den ρ R :=
  Core.Rel.ext fun a b => ⟨And.left, fun hr => ⟨hr, h a b hr⟩⟩

/-- `dom(R) ≤ 𝟙`. -/
theorem Tm.dom_le_id_den {A B : Obj} {R : Tm A B} (ρ : Val) :
    LE.le (Tm.den ρ (Tm.dom R)) (Tm.den ρ (Tm.id (A := A))) := by
  rw [Tm.dom_den]
  exact inf_le_left

/-- `dom(R) = 𝟙 ∩ (R R°)`. -/
theorem Tm.dom_eq_den {A B : Obj} {R : Tm A B} (ρ : Val) :
    Tm.den ρ (Tm.dom R) = Tm.den ρ (Tm.meet Tm.id (Tm.comp R (Tm.conv R))) :=
  Tm.dom_den ρ R

/-- `dom(R) ≤ R R°`. -/
theorem Tm.dom_le_recip_den {A B : Obj} {R : Tm A B} (ρ : Val) :
    LE.le (Tm.den ρ (Tm.dom R)) (Tm.den ρ (Tm.comp R (Tm.conv R))) := by
  rw [Tm.dom_den]
  exact inf_le_right

/-- `dom(R S) ≤ dom(R)`. -/
theorem Tm.dom_comp_le_den {A B C : Obj} {R : Tm A B} {S : Tm B C} (ρ : Val) :
    (Tm.dom (Tm.comp R S)).den ρ ≤ (Tm.dom R).den ρ := by
  simp only [Tm.dom_den, Tm.den]
  exact fun a b ⟨e, c, ⟨d, hr, _⟩, _⟩ => ⟨e, d, hr, e ▸ hr⟩

/-- `𝟙 ≤ R ⟹ dom(R) = 𝟙`. -/
theorem Tm.entire_of_id_le_den {A : Obj} {R : Tm A A} (ρ : Val)
    (h : (Tm.id (A := A)).den ρ ≤ R.den ρ) :
    (Tm.dom R).den ρ = (Tm.id (A := A)).den ρ := by
  rw [Tm.dom_den]
  exact Core.Rel.ext fun a b => ⟨And.left, fun e => ⟨e, a, h a a rfl, e ▸ h a a rfl⟩⟩

/-- `dom(R S) = dom(R dom(S))`. -/
theorem Tm.dom_comp_dom_den {A B C : Obj} {R : Tm A B} {S : Tm B C} (ρ : Val) :
    (Tm.dom (Tm.comp R S)).den ρ = (Tm.dom (Tm.comp R (Tm.dom S))).den ρ := by
  simp only [Tm.dom_den, Tm.den]
  exact Core.Rel.ext fun a b =>
    ⟨fun ⟨e, _, ⟨d, hr, hs⟩, _⟩ => ⟨e, d, ⟨d, hr, rfl, _, hs, hs⟩, ⟨d, e ▸ hr, rfl, _, hs, hs⟩⟩,
     fun ⟨e, _, ⟨d, hr, _, c, hs, _⟩, _⟩ => ⟨e, c, ⟨d, hr, hs⟩, ⟨d, e ▸ hr, hs⟩⟩⟩

/-- `R ≤ R ∪ S`. -/
theorem Tm.leJoinL_den {A B : Obj} {R S : Tm A B} (ρ : Val) :
    LE.le (Tm.den ρ R) (Tm.den ρ (R.join S)) :=
  le_sup_left

/-- `S ≤ R ∪ S`. -/
theorem Tm.leJoinR_den {A B : Obj} {R S : Tm A B} (ρ : Val) :
    LE.le (Tm.den ρ S) (Tm.den ρ (R.join S)) :=
  le_sup_right

/-- `R ≤ R', S ≤ S' ⟹ [R, S] ≤ [R', S']`. -/
theorem Tm.juncMono_den {A B C : Obj} {R R' : Tm A C} {S S' : Tm B C} (ρ : Val)
    (hR : R.den ρ ≤ R'.den ρ) (hS : S.den ρ ≤ S'.den ρ) :
    (Tm.join (.comp (.conv .inl) R) (.comp (.conv .inr) S)).den ρ ≤
      (Tm.join (.comp (.conv .inl) R') (.comp (.conv .inr) S')).den ρ :=
  sup_le_sup (comp_le' (_root_.le_refl _) hR) (comp_le' (_root_.le_refl _) hS)

/-- `R ≤ S, S ≤ R ⟹ R = S`. -/
theorem Tm.leAntisymm_den {A B : Obj} {R S : Tm A B} (ρ : Val) (h₁ : R.den ρ ≤ S.den ρ) (h₂ : S.den ρ ≤ R.den ρ) :
    R.den ρ = S.den ρ :=
  _root_.le_antisymm h₁ h₂

end Rel.Lang
