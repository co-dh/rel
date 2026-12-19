module

public import Rel.Lang.Laws.Map
public import Rel.Lang.Laws.Eunion
public import Rel.Lang.Laws.AopS2_40
public import Rel.Core.Allegory

@[expose] public section

/-! # Sum laws of freyd §5.3 `AOP/A5_3.lean`, on the concrete core

`[R,S]` is `inl°R ∪ inr°S` (`Pre.junc`, a term of its own here: `Tm.junc`). Each `Rel.Lang.Tm.<name>_den` is the law
of one freyd declaration, read off `Tm.den`; `Rel/Programs/Aop/A5_3.lean` states it as a `rel_program` theorem. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `[R,S] : A + B ⟶ C` as the elaborator builds it (`Pre.junc`). -/
abbrev Tm.junc {A B C : Obj} (R : Tm A C) (S : Tm B C) : Tm (.sum A B) C :=
  .join (.comp (.conv .inl) R) (.comp (.conv .inr) S)

section core
variable {α β γ : Type} {R : _root_.Rel α γ} {S : _root_.Rel β γ}

/-- `(R ⊕ S) ∩ ([P,Q] [U,V]°) = (R ∩ P U°) ⊕ (S ∩ Q V°)`, `⊕` the sum of relations `[R inl, S inr]`. -/
theorem sumMap_inter_junc_recip {α α' β β' δ : Type} (R : _root_.Rel α β) (S : _root_.Rel α' β') (P : _root_.Rel α δ)
    (Q : _root_.Rel α' δ) (U : _root_.Rel β δ) (V : _root_.Rel β' δ) :
    Core.Rel.junc (R ≫ Core.Rel.inl) (S ≫ Core.Rel.inr) ⊓ (Core.Rel.junc P Q ≫ (Core.Rel.junc U V)°) =
      Core.Rel.junc ((R ⊓ P ≫ U°) ≫ Core.Rel.inl) ((S ⊓ Q ≫ V°) ≫ Core.Rel.inr) :=
  Core.DistributiveAllegory.sumMap_inf_junc_recip (C := Core.RelObj) (S := .of (α ⊕ α')) (S' := .of (β ⊕ β'))
    (Z := .of δ) Core.Rel.isCoproduct Core.Rel.isCoproduct R S P Q U V

end core

/-- `Λ([R,S]) = [Λ(R), Λ(S)]`: a point of `A + B` has the image list of its own arm. -/
theorem lamDen_junc {A B C : Obj} (R : _root_.Rel A.El C.El) (S : _root_.Rel B.El C.El) :
    lamDen (A := .sum A B) (Core.Rel.junc R S) = Core.Rel.junc (lamDen R) (lamDen S) :=
  Core.Rel.ext fun x g => by
    cases x with
    | inl a => rw [junc_inl, lamDen_iff, lamDen_iff]; simp [junc_inl]
    | inr b => rw [junc_inr, lamDen_iff, lamDen_iff]; simp [junc_inr]

theorem Tm.junc_comp_den {A B C D : Obj} {R : Tm A C} {S : Tm B C} {Z : Tm C D} (ρ : Val) :
    (Tm.comp (Tm.junc R S) Z).den ρ = (Tm.junc (Tm.comp R Z) (Tm.comp S Z)).den ρ := by
  simp only [Tm.den]
  rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (Core.Rel.inl° ≫ R.den ρ) (Core.Rel.inr° ≫ S.den ρ) (Z.den ρ))

/-- Composition distributes over `∪` on the right. -/
theorem Tm.compJoin_den {A B C : Obj} {P : Tm A B} {S T : Tm B C} (ρ : Val) :
    (Tm.comp P (Tm.join S T)).den ρ = (Tm.join (Tm.comp P S) (Tm.comp P T)).den ρ := by
  simp only [Tm.den]
  rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (P.den ρ) (S.den ρ) (T.den ρ))

/-- Composition distributes over `∪` on the left. -/
theorem Tm.joinComp_den {A B C : Obj} {R S : Tm A B} {T : Tm B C} (ρ : Val) :
    (Tm.comp (Tm.join R S) T).den ρ = (Tm.join (Tm.comp R T) (Tm.comp S T)).den ρ := by
  simp only [Tm.den]
  rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (R.den ρ) (S.den ρ) (T.den ρ))

theorem Tm.u1_junc_den {A B C : Obj} {R : Tm A C} {S : Tm B C} (ρ : Val) :
    (Tm.comp (Tm.inl (A := A) (B := B)) (Tm.junc R S)).den ρ = R.den ρ := Core.Rel.inl_junc _ _

theorem Tm.u2_junc_den {A B C : Obj} {R : Tm A C} {S : Tm B C} (ρ : Val) :
    (Tm.comp (Tm.inr (A := A) (B := B)) (Tm.junc R S)).den ρ = S.den ρ := Core.Rel.inr_junc _ _

theorem Tm.junc_unique_den {A B C : Obj} {R : Tm A C} {S : Tm B C} {T : Tm (.sum A B) C} (ρ : Val)
    (h₁ : (Tm.comp Tm.inl T).den ρ = R.den ρ) (h₂ : (Tm.comp Tm.inr T).den ρ = S.den ρ) :
    T.den ρ = (Tm.junc R S).den ρ := by
  simp only [Tm.den] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]; exact (Core.Rel.junc_eta _).symm

/-- `[U,V]° = U° inl ∪ V° inr` as the elaborator builds it (it pushes a converse through `∪` and `≫`). -/
abbrev Tm.juncConv {A B C : Obj} (U : Tm A C) (V : Tm B C) : Tm C (.sum A B) :=
  .join (.comp U.conv .inl) (.comp V.conv .inr)

theorem Tm.juncConv_den {A B C : Obj} {U : Tm A C} {V : Tm B C} (ρ : Val) :
    (Tm.juncConv U V).den ρ = ((Tm.junc U V).den ρ)° :=
  Core.Rel.ext fun d x => by
    change ((U.den ρ)° ≫ Core.Rel.inl ⊔ (V.den ρ)° ≫ Core.Rel.inr) d x ↔ Core.Rel.junc (U.den ρ) (V.den ρ) x d
    cases x <;> simp [junc_inl, junc_inr, flip, Function.flip_def, Core.Rel.inl, Core.Rel.inr,
      Core.Rel.graph]

theorem Tm.junc_recip_junc_den {A B D E : Obj} {U : Tm A D} {V : Tm B D} {R : Tm A E} {S : Tm B E} (ρ : Val) :
    (Tm.comp (Tm.juncConv U V) (Tm.junc R S)).den ρ = (Tm.join (Tm.comp U.conv R) (Tm.comp V.conv S)).den ρ := by
  have : (Tm.comp (Tm.juncConv U V) (Tm.junc R S)).den ρ = ((Tm.junc U V).den ρ)° ≫ (Tm.junc R S).den ρ := by
    change (Tm.juncConv U V).den ρ ≫ _ = _
    rw [Tm.juncConv_den]
  rw [this]
  refine Core.Rel.ext fun d e => ?_
  change (∃ x, Core.Rel.junc (U.den ρ) (V.den ρ) x d ∧ Core.Rel.junc (R.den ρ) (S.den ρ) x e) ↔
    ((∃ a, U.den ρ a d ∧ R.den ρ a e) ∨ ∃ b, V.den ρ b d ∧ S.den ρ b e)
  constructor
  · rintro ⟨x | x, hx, hy⟩
    · exact Or.inl ⟨x, junc_inl.1 hx, junc_inl.1 hy⟩
    · exact Or.inr ⟨x, junc_inr.1 hx, junc_inr.1 hy⟩
  · rintro (⟨a, hu, hr⟩ | ⟨b, hv, hs⟩)
    · exact ⟨Sum.inl a, junc_inl.2 hu, junc_inl.2 hr⟩
    · exact ⟨Sum.inr b, junc_inr.2 hv, junc_inr.2 hs⟩

theorem Tm.Λ_junc_den {A B C : Obj} {R : Tm A C} {S : Tm B C} (ρ : Val) :
    (Tm.junc R S).setLam.den ρ = (Tm.junc R.setLam S.setLam).den ρ := by
  have e : (Tm.lam (Tm.junc R S)).den ρ = (Tm.junc (Tm.lam R) (Tm.lam S)).den ρ := lamDen_junc (R.den ρ) (S.den ρ)
  simp only [Tm.setLam, Tm.toSet, Tm.den] at e ⊢
  rw [e]
  rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (Core.Rel.inl° ≫ lamDen (R.den ρ))
    (Core.Rel.inr° ≫ lamDen (S.den ρ)) (setifyRow.den C.arr C.set []))

theorem Tm.sumMap_inter_junc_recip_den {A A' B B' C : Obj} {R : Tm A B} {S : Tm A' B'} {P : Tm A C} {Q : Tm A' C}
    {U : Tm B C} {V : Tm B' C} (ρ : Val) :
    (Tm.meet (Tm.junc (Tm.comp R Tm.inl) (Tm.comp S Tm.inr)) (Tm.comp (Tm.junc P Q) (Tm.juncConv U V))).den ρ =
      (Tm.junc (Tm.comp (Tm.meet R (Tm.comp P U.conv)) Tm.inl) (Tm.comp (Tm.meet S (Tm.comp Q V.conv)) Tm.inr)).den ρ := by
  change _ ⊓ ((Tm.junc P Q).den ρ ≫ (Tm.juncConv U V).den ρ) = _
  rw [Tm.juncConv_den]
  exact sumMap_inter_junc_recip _ _ _ _ _ _

end Rel.Lang
