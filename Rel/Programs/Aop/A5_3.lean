import Rel.Core.Step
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
    -- `R = Λ(R)∋` needs an array of images at every point, so the premises are `dom(Λ(R)) = 𝟙`, `dom(Λ(S)) = 𝟙`
    -- Freyd.Alg.junc_eq_Λ_junc_eps, 05-datatypes.typ:157
    lean theorem juncEqLamJuncEps' {A C B : Obj} (R0 : _root_.Rel A.El C.El) (R1 : _root_.Rel B.El C.El) (h1 : Eq (α := _root_.Rel A.El A.El) (Eq ⊓ Relation.Comp (β := List C.El) (@Lang.lamDen A C R0) (Relation.Comp (β := { l : List C.El // List.Pairwise (ordVia C.ElK C.El) l }) (@Lang.elemsDen C)° (Relation.Comp (β := List C.El) (@Lang.elemsDen C) (@Lang.lamDen A C R0)°))) Eq) (h2 : Eq (α := _root_.Rel B.El B.El) (Eq ⊓ Relation.Comp (β := List C.El) (@Lang.lamDen B C R1) (Relation.Comp (β := { l : List C.El // List.Pairwise (ordVia C.ElK C.El) l }) (@Lang.elemsDen C)° (Relation.Comp (β := List C.El) (@Lang.elemsDen C) (@Lang.lamDen B C R1)°))) Eq) : Core.Rel.junc R0 R1 = Relation.Comp (β := { l : List C.El // List.Pairwise (ordVia C.ElK C.El) l }) (Core.Rel.junc (Relation.Comp (β := List C.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := List C.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°)) (Relation.Comp (β := List C.El) (@Lang.elemsDen C) (@Lang.memDen C)) := calc
        (Core.Rel.junc R0 R1 : _root_.Rel (A.El ⊕ B.El) C.El)
        _ = (Core.Rel.junc (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (Relation.Comp (β := C.set.El) (@Lang.elemsDen C)° (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C)))) R1 : _root_.Rel (A.El ⊕ B.El) C.El) := by rel_step [] (lamEps.rel (A := A) (B := C) R0 (by rel_step [] h1))
        _ = (Core.Rel.junc (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (Relation.Comp (β := C.set.El) (@Lang.elemsDen C)° (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C)))) (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (Relation.Comp (β := C.set.El) (@Lang.elemsDen C)° (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C)))) : _root_.Rel (A.El ⊕ B.El) C.El) := by rel_step [] (lamEps.rel (A := B) (B := C) R1 (by rel_step [] h2))
        _ = (Relation.Comp (β := C.set.El) (Core.Rel.junc (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°)) (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C)) : _root_.Rel (A.El ⊕ B.El) C.El) := by rel_step [] (juncComp.rel (A := A) (C := C.set) (B := B) (D := C) (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°) (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C)))
    -- Freyd.Alg.u_junc_Λ_eps (first conjunct), 05-datatypes.typ:222
    lean theorem u1JuncLamEps' {A C B : Obj} (R0 : _root_.Rel A.El C.El) (R1 : _root_.Rel B.El C.El) (h1 : Eq (α := _root_.Rel A.El A.El) (Eq ⊓ Relation.Comp (β := List C.El) (@Lang.lamDen A C R0) (Relation.Comp (β := { l : List C.El // List.Pairwise (ordVia C.ElK C.El) l }) (@Lang.elemsDen C)° (Relation.Comp (β := List C.El) (@Lang.elemsDen C) (@Lang.lamDen A C R0)°))) Eq) : Relation.Comp (β := A.El ⊕ B.El) Core.Rel.inl (Relation.Comp (β := { l : List C.El // List.Pairwise (ordVia C.ElK C.El) l }) (Core.Rel.junc (Relation.Comp (β := List C.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := List C.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°)) (Relation.Comp (β := List C.El) (@Lang.elemsDen C) (@Lang.memDen C))) = R0 := calc
        (Relation.Comp (β := (A.sum B).El) Core.Rel.inl (Relation.Comp (β := C.set.El) (Core.Rel.junc (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°)) (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C))) : _root_.Rel A.El C.El)
        _ = (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (Relation.Comp (β := C.set.El) (@Lang.elemsDen C)° (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C))) : _root_.Rel A.El C.El) := by rel_step [] (u1Junc.rel (A := A) (C := C.set) (B := B) (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°))
        _ = (R0 : _root_.Rel A.El C.El) := by rel_step [] (lamEps.rel (A := A) (B := C) R0 (by rel_step [] h1))
    -- Freyd.Alg.u_junc_Λ_eps (second conjunct), 05-datatypes.typ:222
    lean theorem u2JuncLamEps' {A C B : Obj} (R0 : _root_.Rel A.El C.El) (R1 : _root_.Rel B.El C.El) (h1 : Eq (α := _root_.Rel B.El B.El) (Eq ⊓ Relation.Comp (β := List C.El) (@Lang.lamDen B C R1) (Relation.Comp (β := { l : List C.El // List.Pairwise (ordVia C.ElK C.El) l }) (@Lang.elemsDen C)° (Relation.Comp (β := List C.El) (@Lang.elemsDen C) (@Lang.lamDen B C R1)°))) Eq) : Relation.Comp (β := A.El ⊕ B.El) Core.Rel.inr (Relation.Comp (β := { l : List C.El // List.Pairwise (ordVia C.ElK C.El) l }) (Core.Rel.junc (Relation.Comp (β := List C.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := List C.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°)) (Relation.Comp (β := List C.El) (@Lang.elemsDen C) (@Lang.memDen C))) = R1 := calc
        (Relation.Comp (β := (A.sum B).El) Core.Rel.inr (Relation.Comp (β := C.set.El) (Core.Rel.junc (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°)) (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C))) : _root_.Rel B.El C.El)
        _ = (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (Relation.Comp (β := C.set.El) (@Lang.elemsDen C)° (Relation.Comp (β := C.arr.El) (@Lang.elemsDen C) (@Lang.memDen C))) : _root_.Rel B.El C.El) := by rel_step [] (u2Junc.rel (A := A) (C := C.set) (B := B) (Relation.Comp (β := C.arr.El) (@Lang.lamDen A C R0) (@Lang.elemsDen C)°) (Relation.Comp (β := C.arr.El) (@Lang.lamDen B C R1) (@Lang.elemsDen C)°))
        _ = (R1 : _root_.Rel B.El C.El) := by rel_step [] (lamEps.rel (A := B) (B := C) R1 (by rel_step [] h1))
    theorem sumMapInterJuncRecip(R : A ⟶ B, S : A' ⟶ B', P : A ⟶ C, Q : A' ⟶ C, U : B ⟶ C, V : B' ⟶ C) : [R inl, S inr] ∩ ([P, Q] [U, V]°) = [(R ∩ (P U°)) inl, (S ∩ (Q V°)) inr] by Rel.Lang.Tm.sumMap_inter_junc_recip_den  -- Freyd.Alg.sumMap_inter_junc_recip, 05-datatypes.typ:246
    lean theorem sumMapInterJuncRecip' {α α' β β' δ : Type} (R : _root_.Rel α β) (S : _root_.Rel α' β')
        (P : _root_.Rel α δ) (Q : _root_.Rel α' δ) (U : _root_.Rel β δ) (V : _root_.Rel β' δ) :
        Core.Rel.junc (R ≫ Core.Rel.inl) (S ≫ Core.Rel.inr) ⊓ (Core.Rel.junc P Q ≫ (Core.Rel.junc U V)°) =
          Core.Rel.junc ((R ⊓ P ≫ U°) ≫ Core.Rel.inl) ((S ⊓ Q ≫ V°) ≫ Core.Rel.inr) :=
      Rel.Lang.sumMap_inter_junc_recip R S P Q U V

end Rel.Programs
