import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_3

/-! # Sum laws of B&dM §5.3 (`AOP/A5_3.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. `[R,S]` is `inl°R ∪ inr°S`, `R ⊕ S` is `[R inl, S inr]` (prelude `_⊕_`);
`C.u₁`, `C.u₂` are `inl`, `inr` (`Rel/Lang/Laws/AopA5_3.lean`). -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA5_3 where
    theorem juncComp(R : A ⟶ C, S : B ⟶ C, Z : C ⟶ D) : [R, S] Z = [R Z, S Z] by Rel.Lang.Tm.junc_comp_den  -- Freyd.Alg.junc_comp, 05-datatypes.typ:166 and 07-optimisation.typ:822
    theorem u1Junc(R : A ⟶ C, S : B ⟶ C) : inl [R, S] = R by Rel.Lang.Tm.u1_junc_den  -- Freyd.Alg.u₁_junc, 05-datatypes.typ:159
    theorem u2Junc(R : A ⟶ C, S : B ⟶ C) : inr [R, S] = S by Rel.Lang.Tm.u2_junc_den  -- Freyd.Alg.u₂_junc, 05-datatypes.typ:159
    theorem juncUnique(R : A ⟶ C, S : B ⟶ C, T : A+B ⟶ C) if inl T = R, inr T = S then T = [R, S] by Rel.Lang.Tm.junc_unique_den  -- Freyd.Alg.junc_unique, 05-datatypes.typ:159
    theorem juncRecipJunc(U : A ⟶ D, V : B ⟶ D, R : A ⟶ C, S : B ⟶ C) : [U, V]° [R, S] = (U° R) ∪ (V° S) by Rel.Lang.Tm.junc_recip_junc_den  -- Freyd.Alg.junc_recip_junc, 05-datatypes.typ:165
    theorem lamJunc(R : A ⟶ C, S : B ⟶ C) : Λ([R, S]) = [Λ(R), Λ(S)] by Rel.Lang.Tm.Λ_junc_den  -- Freyd.Alg.Λ_junc, 05-datatypes.typ:219
    lean theorem juncComp' {α β γ δ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β γ) (Z : _root_.Rel γ δ) :
        Core.Rel.junc R S ≫ Z = Core.Rel.junc (R ≫ Z) (S ≫ Z) := Core.Rel.junc_comp R S Z
    lean theorem u1Junc' {α β γ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β γ) :
        Core.Rel.inl ≫ Core.Rel.junc R S = R := Core.Rel.inl_junc R S
    lean theorem u2Junc' {α β γ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β γ) :
        Core.Rel.inr ≫ Core.Rel.junc R S = S := Core.Rel.inr_junc R S
    lean theorem juncUnique' {α β γ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β γ) (T : _root_.Rel (α ⊕ β) γ)
        (h₁ : Core.Rel.inl ≫ T = R) (h₂ : Core.Rel.inr ≫ T = S) : T = Core.Rel.junc R S := by
      rw [← h₁, ← h₂]; exact Rel.Lang.junc_eta T
    lean theorem juncRecipJunc' {α β δ ε : Type} (U : _root_.Rel α δ) (V : _root_.Rel β δ) (R : _root_.Rel α ε)
        (S : _root_.Rel β ε) : (Core.Rel.junc U V)° ≫ Core.Rel.junc R S = (U° ≫ R) ⊔ (V° ≫ S) := by
      refine Core.Rel.ext fun d e => ⟨?_, ?_⟩
      · rintro ⟨x | x, hx, hy⟩
        · exact Or.inl ⟨x, (Rel.Lang.junc_inl.1 hx : U x d), Rel.Lang.junc_inl.1 hy⟩
        · exact Or.inr ⟨x, (Rel.Lang.junc_inr.1 hx : V x d), Rel.Lang.junc_inr.1 hy⟩
      · rintro (⟨a, hu, hr⟩ | ⟨b, hv, hs⟩)
        · exact ⟨Sum.inl a, Rel.Lang.junc_inl.2 hu, Rel.Lang.junc_inl.2 hr⟩
        · exact ⟨Sum.inr b, Rel.Lang.junc_inr.2 hv, Rel.Lang.junc_inr.2 hs⟩
    lean theorem lamJunc' {A B C : Obj} (R : _root_.Rel A.El C.El) (S : _root_.Rel B.El C.El) :
        Rel.Lang.lamDen (A := A.sum B) (Core.Rel.junc R S) ≫ Rel.Lang.elemsDen° =
          Core.Rel.junc (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) := by
      have e : Rel.Lang.lamDen (A := A.sum B) (Core.Rel.junc R S) =
          Core.Rel.junc (Rel.Lang.lamDen R) (Rel.Lang.lamDen S) := Core.Rel.ext fun x g => by
        cases x with
        | inl a => rw [Rel.Lang.junc_inl, Rel.Lang.lamDen_iff, Rel.Lang.lamDen_iff]; simp [Rel.Lang.junc_inl]
        | inr b => rw [Rel.Lang.junc_inr, Rel.Lang.lamDen_iff, Rel.Lang.lamDen_iff]; simp [Rel.Lang.junc_inr]
      rw [e, Core.Rel.junc_comp]
    -- `R = Λ(R)∋` needs an array of images at every point, so the premises are `dom(Λ(R)) = 𝟙`, `dom(Λ(S)) = 𝟙`
    -- Freyd.Alg.junc_eq_Λ_junc_eps, 05-datatypes.typ:157
    theorem juncEqLamJuncEps(R : A ⟶ C, S : B ⟶ C) if dom(Λ(R)) = 𝟙, dom(Λ(S)) = 𝟙 then [R, S] = [Λ(R), Λ(S)] ∋ := calc
      [R, S]
        = := lamEps(R)
      [Λ(R) ∋, S]
        = := lamEps(S)
      [Λ(R) ∋, Λ(S) ∋]
        = := juncComp(Λ(R), Λ(S), ∋)
      [Λ(R), Λ(S)] ∋
    lean theorem juncEqLamJuncEps' {A B C : Obj} (R : _root_.Rel A.El C.El) (S : _root_.Rel B.El C.El)
        (hR : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El)
        (hS : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 B.El) :
        Core.Rel.junc R S = Core.Rel.junc (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°)
          (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) := by
      rw [juncComp', lamEps' R hR, lamEps' S hS]
    -- Freyd.Alg.u_junc_Λ_eps (first conjunct), 05-datatypes.typ:222
    theorem u1JuncLamEps(R : A ⟶ C, S : B ⟶ C) if dom(Λ(R)) = 𝟙 then inl [Λ(R), Λ(S)] ∋ = R := calc
      inl [Λ(R), Λ(S)] ∋
        = := u1Junc(Λ(R), Λ(S))
      Λ(R) ∋
        = := lamEps(R)
      R
    lean theorem u1JuncLamEps' {A B C : Obj} (R : _root_.Rel A.El C.El) (S : _root_.Rel B.El C.El)
        (hR : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        (Core.Rel.inl ≫ Core.Rel.junc (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°))
          ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) = R := by
      rw [u1Junc', lamEps' R hR]
    -- Freyd.Alg.u_junc_Λ_eps (second conjunct), 05-datatypes.typ:222
    theorem u2JuncLamEps(R : A ⟶ C, S : B ⟶ C) if dom(Λ(S)) = 𝟙 then inr [Λ(R), Λ(S)] ∋ = S := calc
      inr [Λ(R), Λ(S)] ∋
        = := u2Junc(Λ(R), Λ(S))
      Λ(S) ∋
        = := lamEps(S)
      S
    lean theorem u2JuncLamEps' {A B C : Obj} (R : _root_.Rel A.El C.El) (S : _root_.Rel B.El C.El)
        (hS : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 B.El) :
        (Core.Rel.inr ≫ Core.Rel.junc (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°))
          ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) = S := by
      rw [u2Junc', lamEps' S hS]
    theorem sumMapInterJuncRecip(R : A ⟶ B, S : A' ⟶ B', P : A ⟶ C, Q : A' ⟶ C, U : B ⟶ C, V : B' ⟶ C) : [R inl, S inr] ∩ ([P, Q] [U, V]°) = [(R ∩ (P U°)) inl, (S ∩ (Q V°)) inr] by Rel.Lang.Tm.sumMap_inter_junc_recip_den  -- Freyd.Alg.sumMap_inter_junc_recip, 05-datatypes.typ:246
    lean theorem sumMapInterJuncRecip' {α α' β β' δ : Type} (R : _root_.Rel α β) (S : _root_.Rel α' β')
        (P : _root_.Rel α δ) (Q : _root_.Rel α' δ) (U : _root_.Rel β δ) (V : _root_.Rel β' δ) :
        Core.Rel.junc (R ≫ Core.Rel.inl) (S ≫ Core.Rel.inr) ⊓ (Core.Rel.junc P Q ≫ (Core.Rel.junc U V)°) =
          Core.Rel.junc ((R ⊓ P ≫ U°) ≫ Core.Rel.inl) ((S ⊓ Q ≫ V°) ≫ Core.Rel.inr) :=
      Rel.Lang.sumMap_inter_junc_recip R S P Q U V

end Rel.Programs
