import Rel.Programs.Prelude
import Rel.Programs.Prelude.SourceLean
import Rel.Programs.Aop.S2_30
import Rel.Lang.Laws.AopS2_30
import Rel.Lang.Laws.AopA6_7
import Rel.Core.Step

/-! # Closure laws of freyd §6.7 (`AOP/A6_7.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. `star(R)` is the prelude's `μX : 𝟙 ∪ (R X)` (`Rel/Lang/Laws/AopA6_7.lean`). -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopS2_30 in
rel_program aopA6_7 where
    -- Freyd.Alg.preorder_prefixed, 06-recursive.typ:527
    lean theorem preorderPrefixed' {A : Obj} (R0 : _root_.Rel A.El A.El) (R1 : _root_.Rel A.El A.El) (h1 : Eq ≤ R1) (h2 : R1 ≫ R1 ≤ R1) (h3 : R0 ≤ R1) : Eq ⊔ R0 ≫ R1 ≤ R1 := calc
        (Eq ⊔ R0 ≫ R1 : _root_.Rel A.El A.El)
        _ ≤ (Eq ⊔ R1 ≫ R1 : _root_.Rel A.El A.El) := by rel_step [] (h3)
        _ ≤ (Eq ⊔ R1 : _root_.Rel A.El A.El) := by rel_step [] (h2)
        _ ≤ (R1 : _root_.Rel A.El A.El) := by 
          first
          | have h := (h1)
            exact sup_le h le_rfl
            done
          | rel_step [] (h1)
    -- Freyd.Alg.comp_star_body_le, 10-appendix.typ:470
    lean theorem compStarBodyLe' {E D : Obj} (R0 : _root_.Rel E.El E.El) (R1 : _root_.Rel D.El E.El) (R2 : _root_.Rel D.El D.El) (R3 : _root_.Rel E.El E.El) (h1 : R1 ≫ R0 ≤ R2 ≫ R1) : R1 ≫ (Eq ⊔ R0 ≫ R3) ≤ R1 ⊔ R2 ≫ R1 ≫ R3 := calc
        (R1 ≫ (Eq ⊔ R0 ≫ R3) : _root_.Rel D.El E.El)
        _ ≤ (R1 ⊔ R2 ≫ R1 ≫ R3 : _root_.Rel D.El E.El) := by 
          first
          | have h := (h1)
            (try simp only [Lang.Tm.den, Core.Rel.comp_union, Relation.comp_eq] at h ⊢); exact sup_le_sup_left (by rw [← Relation.comp_assoc, ← Relation.comp_assoc]; exact Lang.comp_le' h le_rfl) _
            done
          | rel_step [] (h1)
    -- Freyd.Alg.theta_zero_right, 06-recursive.typ:595
    lean theorem thetaZeroRight' {A B : Obj} (R0 : _root_.Rel A.El A.El) (R1 : _root_.Rel B.El A.El) : (R1 ⊔ Core.Rel.mu fun X => ⊥ ⊔ X ≫ R0 \ R1) = R1 := calc
        (R1 ⊔ Core.Rel.mu fun X => ⊥ ⊔ X ≫ R0 \ R1 : _root_.Rel B.El A.El)
        _ = (R1 : _root_.Rel B.El A.El) := by 
          first
          | have h := (leJoinL.rel (A := B) (B := A) R1 (Core.Rel.mu fun X => ⊥ ⊔ X ≫ R0 \ R1))
            (try simp only [Lang.Tm.den, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self] at h ⊢); exact le_antisymm (sup_le le_rfl ((Core.Rel.mu_le (fun _ _ hx => hx.elim id fun ⟨⟨_, hf, _⟩, _⟩ => hf)).trans bot_le)) h
            done
          | rel_step [] (leJoinL.rel (A := B) (B := A) R1 (Core.Rel.mu fun X => ⊥ ⊔ X ≫ R0 \ R1))

    -- `star(R)` at the identity universe is the den's closure `cstar`; every row below cites a `Rel.Lang` closure law through it
    lean theorem starCstar' {A : Obj} (R : _root_.Rel A.El A.El) : prelude.star.rel (𝟙 A.El) R = Rel.Lang.cstar R := by
      delta prelude.star.rel; simp only [Relation.eq_comp]
    -- Freyd.Alg.id_le_star, 06-recursive.typ:495
    lean theorem idLeStar' {A : Obj} (R : _root_.Rel A.El A.El) : 𝟙 A.El ≤ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.id_le_cstar R
    -- Freyd.Alg.le_star, 06-recursive.typ:504
    lean theorem leStar' {A : Obj} (R : _root_.Rel A.El A.El) : R ≤ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.le_cstar R
    -- Freyd.Alg.star_trans, 06-recursive.typ:519
    lean theorem starTrans' {A : Obj} (R : _root_.Rel A.El A.El) :
        prelude.star.rel (𝟙 A.El) R ≫ prelude.star.rel (𝟙 A.El) R ≤ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.cstar_trans R
    -- Freyd.Alg.star_le_of_preorder, 06-recursive.typ:531
    lean theorem starLeOfPreorder' {A : Obj} (R X : _root_.Rel A.El A.El) (h1 : 𝟙 A.El ≤ X) (h2 : X ≫ X ≤ X) (h3 : R ≤ X) :
        prelude.star.rel (𝟙 A.El) R ≤ X := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.cstar_le_of_preorder h1 h2 h3
    -- Freyd.Alg.star_simulation_step, 09-dynamic.typ:450
    lean theorem starSimulationStep' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (h : B ≫ A ≤ C ≫ B) : (prelude.star.rel (𝟙 D.El) C ≫ B) ≫ A ≤ prelude.star.rel (𝟙 D.El) C ≫ B := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.cstar_simulation_step h
    -- the premise of `starLePrefixed` in `starSimulation`: `B \ (star(C) B)` is a prefixed point of star(A)'s body
    lean theorem starSimulationPrefixed' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (h : B ≫ A ≤ C ≫ B) :
        𝟙 E.El ⊔ A ≫ Core.Rel.ldiv B (prelude.star.rel (𝟙 D.El) C ≫ B) ≤ Core.Rel.ldiv B (prelude.star.rel (𝟙 D.El) C ≫ B) := by
      rw [aopA6_7.starCstar']
      refine (Core.Rel.galois_ldiv _ _ _).1 ((Rel.Lang.comp_star_body_le h _).trans (sup_le ?_ ?_))
      · exact fun a b hB => ⟨a, Rel.Lang.id_le_cstar C a a rfl, hB⟩
      · refine (Core.Rel.comp_mono le_rfl ((Core.Rel.galois_ldiv _ _ _).2 le_rfl)).trans ?_
        rw [← Relation.comp_assoc]; exact Core.Rel.comp_mono (Rel.Lang.comp_cstar_le C) le_rfl
    -- Freyd.Alg.star_simulation, 09-dynamic.typ:450
    lean theorem starSimulation' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (h : B ≫ A ≤ C ≫ B) : B ≫ prelude.star.rel (𝟙 E.El) A ≤ prelude.star.rel (𝟙 D.El) C ≫ B := by
      rw [aopA6_7.starCstar', aopA6_7.starCstar']; exact Rel.Lang.cstar_simulation h
    -- `θ(P,Q) = P ∪ (μX : Q ∪ (X R − P))`, written out; freyd's `theta` is not a prelude definition
    -- Freyd.Alg.theta_zero_left, 06-recursive.typ:586
    lean theorem thetaZeroLeft' {A B : Obj} (R : _root_.Rel A.El A.El) (S : _root_.Rel B.El A.El) :
        ⊥ ⊔ Core.Rel.mu (fun X => S ⊔ (X ≫ R) \ ⊥) = S ≫ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.theta_zero_left R S
    -- `Λ` is partial (a set must be a finite sorted list), so the sets of `R R*` are assumed to exist, as freyd's power allegory has `Λ` total
    -- Freyd.Alg.Λ_star, 06-recursive.typ:540
    lean theorem lamStar' {A : Obj} (R : _root_.Rel A.El A.El)
        (h : dom (Rel.Lang.lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        Rel.Lang.lamDen (prelude.star.rel (𝟙 A.El) R) ≫ Rel.Lang.elemsDen° =
          Core.Rel.rpair (Rel.Lang.lamDen (𝟙 A.El) ≫ Rel.Lang.elemsDen°)
            (Rel.Lang.lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ Rel.Lang.elemsDen°) ≫ prelude.cup.rel (X0 := A) := by
      have hf : 𝟙 A.El ⊔ R ≫ prelude.star.rel (𝟙 A.El) R = prelude.star.rel (𝟙 A.El) R := by simpa only [rel_den, rel_hom] using preludeLean.starFix R
      conv_lhs => rw [← hf]
      simpa only [rel_den, rel_hom] using preludeLean.lamUnion _ _ ((_root_.Rel.Lang.dom_pair _).symm.trans ((Rel.Lang.lamSet_dom _).2 fun a => ⟨[a], fun c (e : a = c) => e ▸ List.mem_singleton_self a⟩)) ((_root_.Rel.Lang.dom_pair _).symm.trans h)
-- not ported: star_simulation_by_fusion (Freyd.Alg.star_simulation_by_fusion, 10-appendix.typ:471): the statement is `starSimulation`'s, proved there by fusion instead
-- not ported: star_div_prefixed (Freyd.Alg.star_div_prefixed, 06-recursive.typ:515): a step of freyd's division proof of `starTrans`; `starTrans` is proved directly
end Rel.Programs
