import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopS2_30

/-! # Division laws of freyd §2.30 (`Freyd/S2_30.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. `R/S` and `R\S` read their operands whole, within the identity universes
(`Rel/Lang/Laws/AopS2_30.lean`: `ldivDen_id`, `rdivDen_id`). -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopS2_30 where
    theorem divCompLe(R : A ⟶ C, S : B ⟶ C) : (R / S) S ⊑ R by Rel.Lang.Tm.div_comp_le_den  -- Freyd.Alg.DivisionAllegory.div_comp_le, 00-laws.typ:311
    theorem divComp(X : A ⟶ D, S : B ⟶ D, W : C ⟶ D) : (X / S) (S / W) ⊑ X / W by Rel.Lang.Tm.div_comp_den  -- Freyd.Alg.div_comp, 00-laws.typ:334
    theorem divCompAssoc(X : A ⟶ D, S₁ : B ⟶ C, S₂ : C ⟶ D) : X / (S₁ S₂) = (X / S₂) / S₁ by Rel.Lang.Tm.div_comp_assoc_den  -- Freyd.Alg.div_comp_assoc, 00-laws.typ:105
    theorem divInterEq(R : A ⟶ C, R' : A ⟶ C, S : B ⟶ C) : (R ∩ R') / S = (R / S) ∩ (R' / S) by Rel.Lang.Tm.div_inter_eq_den  -- Freyd.Alg.div_inter_eq, 00-laws.typ:54
    -- Freyd.Alg.div_self_comp, 00-laws.typ:346
    lean theorem divSelfComp' {A B : Obj} (R0 : _root_.Rel A.El B.El) : (@Lang.ldivDen B A A R0° R0° Eq Eq)° ≫ R0 = R0 := calc
        ((@Lang.ldivDen B A A R0° R0° Eq Eq)° ≫ R0 : _root_.Rel A.El B.El)
        _ = (R0 : _root_.Rel A.El B.El) := by first | (have h := (divCompLe.rel (A := A) (C := B) (B := A) R0 R0); try (simp only [Lang.Tm.den, Lang.Val.bind, reduceIte, ↓reduceDIte, and_self, Lang.rdivDen_id] at h ⊢); exact le_antisymm h fun a c hc => ⟨a, fun _ hd => hd, hc⟩; done) | rel_step [] (divCompLe.rel (A := A) (C := B) (B := A) R0 R0)
    theorem oneLeDivSelf(X : A ⟶ B) : 𝟙 ⊑ X / X by Rel.Lang.Tm.one_le_div_self_den  -- Freyd.Alg.one_le_div_self, 00-laws.typ:338
    -- Freyd.Alg.div_self_comp_self, 00-laws.typ:342
    lean theorem divSelfCompSelfLe' {A B : Obj} (R0 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel A.El A.El) (Relation.Comp (β := A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (@Lang.ldivDen B A A R0° R0° Eq Eq)°) (@Lang.ldivDen B A A R0° R0° Eq Eq)° := calc
        (Relation.Comp (β := A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (@Lang.ldivDen B A A R0° R0° Eq Eq)° : _root_.Rel A.El A.El)
        _ ≤ ((@Lang.ldivDen B A A R0° R0° Eq Eq)° : _root_.Rel A.El A.El) := by rel_step [] (divComp.rel (A := A) (D := B) (B := A) (C := A) R0 R0 R0)
    lean theorem divSelfCompSelfGe' {A B : Obj} (R0 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel A.El A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (Relation.Comp (β := A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (@Lang.ldivDen B A A R0° R0° Eq Eq)°) := calc
        ((@Lang.ldivDen B A A R0° R0° Eq Eq)° : _root_.Rel A.El A.El)
        _ = ((@Lang.ldivDen B A A R0° R0° Eq Eq)° : _root_.Rel A.El A.El) := by rel_step [] (idComm.rel (A := A) (B := A) ((@Lang.ldivDen B A A R0° R0° Eq Eq)°))
        _ ≤ (Relation.Comp (β := A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (@Lang.ldivDen B A A R0° R0° Eq Eq)° : _root_.Rel A.El A.El) := by rel_step [] (oneLeDivSelf.rel (A := A) (B := B) R0)
    lean theorem divSelfCompSelf' {A B : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel A.El A.El) (Relation.Comp (β := A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (@Lang.ldivDen B A A R0° R0° Eq Eq)°) (@Lang.ldivDen B A A R0° R0° Eq Eq)° := calc
        (Relation.Comp (β := A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (@Lang.ldivDen B A A R0° R0° Eq Eq)° : _root_.Rel A.El A.El)
        _ = ((@Lang.ldivDen B A A R0° R0° Eq Eq)° : _root_.Rel A.El A.El) := by rel_step [] (leAntisymm.rel (A := A) (B := A) (Relation.Comp (β := A.El) (@Lang.ldivDen B A A R0° R0° Eq Eq)° (@Lang.ldivDen B A A R0° R0° Eq Eq)°) ((@Lang.ldivDen B A A R0° R0° Eq Eq)°) (by rel_step [] (divSelfCompSelfLe' (A := A) (B := B) R0)) (by rel_step [] (divSelfCompSelfGe' (A := A) (B := B) R0)))
    theorem divUnion(X : A ⟶ C, S₁ : B ⟶ C, S₂ : B ⟶ C) : X / (S₁ ∪ S₂) = (X / S₁) ∩ (X / S₂) by Rel.Lang.Tm.div_union_den  -- Freyd.Alg.div_union, 00-laws.typ:352
    theorem leftDivComp(S₁ : A ⟶ B, S₂ : B ⟶ C, X : A ⟶ D) : (S₁ S₂) \ X = S₂ \ (S₁ \ X) by Rel.Lang.Tm.left_div_comp_den  -- Freyd.Alg.leftDiv_comp, 00-laws.typ:117
    theorem leftDivCompLe(S : A ⟶ B, X : A ⟶ C) : S (S \ X) ⊑ X by Rel.Lang.Tm.left_div_comp_le_den  -- Freyd.Alg.leftDiv_comp_le, 00-laws.typ:314
    theorem leftDivDiv(S : A ⟶ B, X : A ⟶ D, W : C ⟶ D) : S \ (X / W) = (S \ X) / W by Rel.Lang.Tm.left_div_div_den  -- Freyd.Alg.leftDiv_div, 00-laws.typ:107
    theorem leftDivInter(S : A ⟶ B, R : A ⟶ C, R' : A ⟶ C) : S \ (R ∩ R') = (S \ R) ∩ (S \ R') by Rel.Lang.Tm.left_div_inter_den  -- Freyd.Alg.leftDiv_inter, 00-laws.typ:61

    -- `/`, `\` at the whole types are `Core.Rel.rdiv`, `Core.Rel.ldiv`
    lean theorem divCompLe' {α β γ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β γ) : Core.Rel.rdiv R S ≫ S ≤ R :=
      (Core.Rel.galois_rdiv S).l_u_le R
    lean theorem divComp' {α β γ δ : Type} (X : _root_.Rel α δ) (S : _root_.Rel β δ) (W : _root_.Rel γ δ) :
        Core.Rel.rdiv X S ≫ Core.Rel.rdiv S W ≤ Core.Rel.rdiv X W := fun _ _ ⟨_, h1, h2⟩ d hw => h1 d (h2 d hw)
    lean theorem divCompAssoc' {α β γ δ : Type} (X : _root_.Rel α δ) (S₁ : _root_.Rel β γ) (S₂ : _root_.Rel γ δ) :
        Core.Rel.rdiv X (S₁ ≫ S₂) = Core.Rel.rdiv (Core.Rel.rdiv X S₂) S₁ := Core.Rel.rdiv_comp X S₁ S₂
    lean theorem divInterEq' {α β γ : Type} (R R' : _root_.Rel α γ) (S : _root_.Rel β γ) :
        Core.Rel.rdiv (R ⊓ R') S = Core.Rel.rdiv R S ⊓ Core.Rel.rdiv R' S := Core.Rel.rdiv_inter R R' S
    lean theorem oneLeDivSelf' {α β : Type} (X : _root_.Rel α β) : 𝟙 α ≤ Core.Rel.rdiv X X := fun _ _ e _ h => e ▸ h
    lean theorem divUnion' {α β γ : Type} (X : _root_.Rel α γ) (S₁ S₂ : _root_.Rel β γ) :
        Core.Rel.rdiv X (S₁ ⊔ S₂) = Core.Rel.rdiv X S₁ ⊓ Core.Rel.rdiv X S₂ := Core.Rel.rdiv_union X S₁ S₂
    lean theorem leftDivComp' {α β γ δ : Type} (S₁ : _root_.Rel α β) (S₂ : _root_.Rel β γ) (X : _root_.Rel α δ) :
        Core.Rel.ldiv (S₁ ≫ S₂) X = Core.Rel.ldiv S₂ (Core.Rel.ldiv S₁ X) := Core.Rel.ldiv_comp S₁ S₂ X
    lean theorem leftDivCompLe' {α β γ : Type} (S : _root_.Rel α β) (X : _root_.Rel α γ) : S ≫ Core.Rel.ldiv S X ≤ X :=
      (Core.Rel.galois_ldiv S).l_u_le X
    lean theorem leftDivDiv' {α β γ δ : Type} (S : _root_.Rel α β) (X : _root_.Rel α δ) (W : _root_.Rel γ δ) :
        Core.Rel.ldiv S (Core.Rel.rdiv X W) = Core.Rel.rdiv (Core.Rel.ldiv S X) W :=
      Core.Rel.ext fun _ _ => ⟨fun h d hw a hs => h a hs d hw, fun h a hs d hw => h d hw a hs⟩
    lean theorem leftDivInter' {α β γ : Type} (S : _root_.Rel α β) (R R' : _root_.Rel α γ) :
        Core.Rel.ldiv S (R ⊓ R') = Core.Rel.ldiv S R ⊓ Core.Rel.ldiv S R' := Core.Rel.ldiv_inter S R R'

-- not ported: divOne (Freyd.Alg.div_one): `R / 𝟙` does not elaborate ("a term that needs keys where none are supplied"): the operand `𝟙` of `/` is read whole, which needs a universe the abstract object β has not

end Rel.Programs
