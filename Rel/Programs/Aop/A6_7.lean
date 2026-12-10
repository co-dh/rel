import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Programs.Aop.S2_30
import Rel.Lang.Laws.AopS2_30
import Rel.Lang.Laws.AopA6_7

/-! # Closure laws of freyd §6.7 (`AOP/A6_7.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. `star(R)` is the prelude's `μX : 𝟙 ∪ (R X)` (`Rel/Lang/Laws/AopA6_7.lean`). -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopS2_30 in
rel_program aopA6_7 where
    -- Freyd.Alg.id_le_star, 06-recursive.typ:495
    theorem idLeStar(R : A ⟶ A) : 𝟙 ⊑ star(R) := calc
      𝟙
        ⊑ := leJoinL(𝟙, R star(R))
      𝟙 ∪ (R star(R))
        = := starFix(R)
      star(R)
    -- Freyd.Alg.le_star, 06-recursive.typ:504
    theorem leStar(R : A ⟶ A) : R ⊑ star(R) := calc
      R
        = := idComm(R)
      R 𝟙
        ⊑ := idLeStar(R)
      R star(R)
        ⊑ := leJoinR(𝟙, R star(R))
      𝟙 ∪ (R star(R))
        = := starFix(R)
      star(R)
    -- Freyd.Alg.star_trans, 06-recursive.typ:519
    theorem starTrans(R : A ⟶ A) : star(R) star(R) ⊑ star(R) := calc
      star(R) star(R)
        = := starLinear(R, star(R))
      μX : star(R) ∪ (R X)
        ⊑ := leJoinR(𝟙, R star(R)) by simp only [Lang.Tm.den, Lang.Tm.argDen, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self, Relation.eq_comp] at h ⊢; erw [Lang.Prim.den_star] at h ⊢; refine Core.Rel.mu_le (sup_le le_rfl (h.trans (Core.Rel.mu_prefixed (φ := fun X => _ ⊔ Relation.Comp _ X) ?_))); intro _ _ hXY _ _ hx; exact hx.elim Or.inl fun ⟨c, hR, hX⟩ => Or.inr ⟨c, hR, hXY _ _ hX⟩
      star(R)
    -- Freyd.Alg.preorder_prefixed, 06-recursive.typ:527
    lean theorem preorderPrefixed' {A : Obj} (R0 : _root_.Rel A.El A.El) (R1 : _root_.Rel A.El A.El) (h1 : Eq ≤ R1) (h2 : R1 ≫ R1 ≤ R1) (h3 : R0 ≤ R1) : Eq ⊔ R0 ≫ R1 ≤ R1 := calc
        (Eq ⊔ R0 ≫ R1 : _root_.Rel A.El A.El)
        _ ≤ (Eq ⊔ R1 ≫ R1 : _root_.Rel A.El A.El) := by rel_step [] (h3)
        _ ≤ (Eq ⊔ R1 : _root_.Rel A.El A.El) := by rel_step [] (h2)
        _ ≤ (R1 : _root_.Rel A.El A.El) := by first | (have h := (h1); exact sup_le h le_rfl; done) | rel_step [] (h1)
    -- Freyd.Alg.star_le_of_preorder, 06-recursive.typ:531
    lean theorem starLeOfPreorder' {A : Obj} (R0 : _root_.Rel A.El A.El) (R1 : _root_.Rel A.El A.El) (h1 : Eq ≤ R1) (h2 : R1 ≫ R1 ≤ R1) (h3 : R0 ≤ R1) : (Core.Rel.mu fun X => Eq ⊔ R0 ≫ X) ≤ R1 := calc
        (Core.Rel.mu fun X => Eq ⊔ R0 ≫ X : _root_.Rel A.El A.El)
        _ ≤ (R1 : _root_.Rel A.El A.El) := by rel_step [] (starLePrefixed.rel (A := A) R0 R1 (by rel_step [] (preorderPrefixed' (A := A) R0 R1 (by rel_step [] h1) (by rel_step [] h2) (by rel_step [] h3))))
    -- Freyd.Alg.star_simulation_step, 09-dynamic.typ:450
    lean theorem starSimulationStep' {E D : Obj} (R0 : _root_.Rel E.El E.El) (R1 : _root_.Rel D.El E.El) (R2 : _root_.Rel D.El D.El) (h1 : R1 ≫ R0 ≤ R2 ≫ R1) : LE.le (α := _root_.Rel D.El E.El) ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1 ≫ R0) ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1) := calc
        ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1 ≫ R0 : _root_.Rel D.El E.El)
        _ ≤ ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R2 ≫ R1 : _root_.Rel D.El E.El) := by rel_step [] h1
        _ ≤ (Relation.Comp (β := D.El) (Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1) : _root_.Rel D.El E.El) := by rel_step [] (leStar.rel (A := D) R2)
        _ ≤ ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1 : _root_.Rel D.El E.El) := by rel_step [] (starTrans.rel (A := D) R2)
    -- the premise of `starLePrefixed` in `starSimulation`: `B \ (star(C) B)` is a prefixed point of star(A)'s body
    theorem starSimulationPrefixed(A : E ⟶ E, B : D ⟶ E, C : D ⟶ D) if h : B A ⊑ C B then 𝟙 ∪ (A (B \ (star(C) B))) ⊑ B \ (star(C) B) := calc
      𝟙 ∪ (A (B \ (star(C) B)))
        ⊑ := h by simp only [Lang.Tm.den, Lang.Tm.argDen, Lang.ldivDen_id, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self, Relation.eq_comp] at h ⊢; erw [Lang.Prim.den_star]; refine (Core.Rel.galois_ldiv _ _ _).1 ?_; dsimp only; rw [Core.Rel.comp_union, Relation.comp_eq]; refine sup_le (by simpa only [Relation.eq_comp] using Lang.comp_le' (Lang.id_le_cstar _) (le_refl _)) ?_; rw [← Relation.comp_assoc]; refine (Lang.comp_le' h le_rfl).trans ?_; rw [Relation.comp_assoc]; refine (Lang.comp_le' le_rfl ((Core.Rel.galois_ldiv _ _ _).2 le_rfl)).trans ?_; rw [← Relation.comp_assoc]; exact Lang.comp_le' ((Lang.comp_le' (Lang.le_cstar _) le_rfl).trans (Lang.cstar_trans _)) le_rfl
      B \ (star(C) B)
    -- Freyd.Alg.star_simulation, 09-dynamic.typ:450
    lean theorem starSimulation' {E D : Obj} (R0 : _root_.Rel E.El E.El) (R1 : _root_.Rel D.El E.El) (R2 : _root_.Rel D.El D.El) (h1 : R1 ≫ R0 ≤ R2 ≫ R1) : (R1 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X) ≤ (Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1 := calc
        (R1 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X : _root_.Rel D.El E.El)
        _ ≤ (R1 ≫ @Lang.ldivDen D E E R1 ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1) Eq Eq : _root_.Rel D.El E.El) := by rel_step [] (starLePrefixed.rel (A := E) R0 (@Lang.ldivDen D E E R1 ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1) Eq Eq) (by rel_step [] (starSimulationPrefixed.rel (E := E) (D := D) R0 R1 R2 (by rel_step [] h1))))
        _ ≤ ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1 : _root_.Rel D.El E.El) := by rel_step [] (leftDivCompLe.rel (A := D) (B := E) (C := E) R1 ((Core.Rel.mu fun X => Eq ⊔ R2 ≫ X) ≫ R1))
    -- Freyd.Alg.comp_star_body_le, 10-appendix.typ:470
    lean theorem compStarBodyLe' {E D : Obj} (R0 : _root_.Rel E.El E.El) (R1 : _root_.Rel D.El E.El) (R2 : _root_.Rel D.El D.El) (R3 : _root_.Rel E.El E.El) (h1 : R1 ≫ R0 ≤ R2 ≫ R1) : R1 ≫ (Eq ⊔ R0 ≫ R3) ≤ R1 ⊔ R2 ≫ R1 ≫ R3 := calc
        (R1 ≫ (Eq ⊔ R0 ≫ R3) : _root_.Rel D.El E.El)
        _ ≤ (R1 ⊔ R2 ≫ R1 ≫ R3 : _root_.Rel D.El E.El) := by first | (have h := (h1); try (simp only [Lang.Tm.den, Core.Rel.comp_union, Relation.comp_eq] at h ⊢); exact sup_le_sup_left (by rw [← Relation.comp_assoc, ← Relation.comp_assoc]; exact Lang.comp_le' h le_rfl) _; done) | rel_step [] (h1)
    -- `θ(P,Q) = P ∪ (μX : Q ∪ (X R − P))`, written out; freyd's `theta` is not a prelude definition
    -- Freyd.Alg.theta_zero_left, 06-recursive.typ:586
    theorem thetaZeroLeft(R : A ⟶ A, S : B ⟶ A) : 𝟘 ∪ (μX : S ∪ ((X R) − 𝟘)) = S star(R) := calc
      𝟘 ∪ (μX : S ∪ ((X R) − 𝟘))
        = := leJoinR(𝟘, μX : S ∪ ((X R) − 𝟘)) by simp only [Lang.Tm.den, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self]; rw [bot_sup_eq]; congr 1; funext X; exact Core.Rel.ext fun _ _ => ⟨Or.imp id (·.1), Or.imp id fun hx => ⟨hx, id⟩⟩
      μX : S ∪ (X R)
        = := starLinear(R°, S°) by simp only [Lang.Tm.den, Lang.Tm.argDen, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self] at h ⊢; erw [Lang.Prim.den_star] at h ⊢; refine Eq.trans ?_ ((congrArg flip h).trans ?_); { exact le_antisymm (Core.Rel.mu_le fun a b hx Y hY => hx.elim (fun hS => hY b a (Or.inl hS)) fun ⟨c, hX, hR⟩ => hY b a (Or.inr ⟨c, hR, hX Y hY⟩)) fun a b hx Y hY => hx (fun b a => Y a b) fun b a hy => hy.elim (fun hS => hY a b (Or.inl hS)) fun ⟨c, hR, hX⟩ => hY a b (Or.inr ⟨c, hX, hR⟩) }; rw [Relation.flip_comp]; exact congrArg (Relation.Comp _) (le_antisymm (fun a b hx => hx (fun b a => Lang.cstar _ a b) fun b a hy => hy.elim (fun e => Lang.id_le_cstar _ a b e.symm) fun ⟨c, hR, hX⟩ => Lang.cstar_comp_le _ a b ⟨c, hX, hR⟩) (fun a b hx => hx (fun a b => Lang.cstar (flip _) b a) fun a b hy => hy.elim (fun e => Lang.id_le_cstar (flip _) b a e.symm) fun ⟨c, hR, hX⟩ => Lang.cstar_comp_le (flip _) b a ⟨c, hX, hR⟩))
      S star(R)
    -- Freyd.Alg.theta_zero_right, 06-recursive.typ:595
    theorem thetaZeroRight(R : A ⟶ A, P : B ⟶ A) : P ∪ (μX : 𝟘 ∪ ((X R) − P)) = P := calc
      P ∪ (μX : 𝟘 ∪ ((X R) − P))
        = := leJoinL(P, μX : 𝟘 ∪ ((X R) − P)) by simp only [Lang.Tm.den, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self] at h ⊢; exact le_antisymm (sup_le le_rfl ((Core.Rel.mu_le (fun _ _ hx => hx.elim id fun ⟨⟨_, hf, _⟩, _⟩ => hf)).trans bot_le)) h
      P

    -- `Λ` is partial (a set must be a finite sorted list), so the sets of `R R*` are assumed to exist, as freyd's power allegory has `Λ` total
    -- Freyd.Alg.Λ_star, 06-recursive.typ:540
    lean theorem lamStar' {A : Obj} (R0 : _root_.Rel A.El A.El) (h1 : Eq (α := _root_.Rel A.El A.El) (Eq ⊓ Relation.Comp (β := List A.El) (@Lang.lamDen A A (R0 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X)) (Relation.Comp (β := { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l }) (@Lang.elemsDen A)° (Relation.Comp (β := List A.El) (@Lang.elemsDen A) (@Lang.lamDen A A (R0 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X))°))) Eq) : Eq (α := _root_.Rel A.El { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l }) (Relation.Comp (β := List A.El) (@Lang.lamDen A A (Core.Rel.mu fun X => Eq ⊔ R0 ≫ X)) (@Lang.elemsDen A)°) (Relation.Comp (β := { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l } × { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l }) (Core.Rel.rpair (@τ.rel A) (Relation.Comp (β := List A.El) (@Lang.lamDen A A (R0 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X)) (@Lang.elemsDen A)°)) (@cup.rel A)) := calc
        (Relation.Comp (β := A.arr.El) (@Lang.lamDen A A (Core.Rel.mu fun X => Eq ⊔ R0 ≫ X)) (@Lang.elemsDen A)° : _root_.Rel A.El { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l })
        _ = (Relation.Comp (β := A.arr.El) (@Lang.lamDen A A (Eq ⊔ R0 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X)) (@Lang.elemsDen A)° : _root_.Rel A.El { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l }) := by rel_step [] (starFix.rel (A := A) R0)
        _ = (Relation.Comp (β := (A.set.prod A.set).El) (Core.Rel.rpair (@τ.rel A) (Relation.Comp (β := A.arr.El) (@Lang.lamDen A A (R0 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X)) (@Lang.elemsDen A)°)) (@cup.rel A) : _root_.Rel A.El { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l }) := by rel_step [τ] (lamUnion.rel (A := A) (B := A) (Eq) (R0 ≫ Core.Rel.mu fun X => Eq ⊔ R0 ≫ X) (by rel_step [τ] (lamIdDom.rel («lamIdDom#0» := A))) (by rel_step [] h1))
    -- `star(R)` at the identity universe is the den's closure `cstar`; every row below cites a `Rel.Lang` closure law through it
    lean theorem starCstar' {A : Obj} (R : _root_.Rel A.El A.El) : prelude.star.rel (𝟙 A.El) R = Rel.Lang.cstar R := by
      delta prelude.star.rel; simp only [Relation.eq_comp]
    lean theorem idLeStar' {A : Obj} (R : _root_.Rel A.El A.El) : 𝟙 A.El ≤ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.id_le_cstar R
    lean theorem leStar' {A : Obj} (R : _root_.Rel A.El A.El) : R ≤ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.le_cstar R
    lean theorem starTrans' {A : Obj} (R : _root_.Rel A.El A.El) :
        prelude.star.rel (𝟙 A.El) R ≫ prelude.star.rel (𝟙 A.El) R ≤ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.cstar_trans R
    lean theorem starSimulationPrefixed' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (h : B ≫ A ≤ C ≫ B) :
        𝟙 E.El ⊔ A ≫ Core.Rel.ldiv B (prelude.star.rel (𝟙 D.El) C ≫ B) ≤ Core.Rel.ldiv B (prelude.star.rel (𝟙 D.El) C ≫ B) := by
      rw [aopA6_7.starCstar']
      refine (Core.Rel.galois_ldiv _ _ _).1 ((Rel.Lang.comp_star_body_le h _).trans (sup_le ?_ ?_))
      · exact fun a b hB => ⟨a, Rel.Lang.id_le_cstar C a a rfl, hB⟩
      · refine (Core.Rel.comp_mono le_rfl ((Core.Rel.galois_ldiv _ _ _).2 le_rfl)).trans ?_
        rw [← Relation.comp_assoc]; exact Core.Rel.comp_mono (Rel.Lang.comp_cstar_le C) le_rfl
    lean theorem thetaZeroLeft' {A B : Obj} (R : _root_.Rel A.El A.El) (S : _root_.Rel B.El A.El) :
        ⊥ ⊔ Core.Rel.mu (fun X => S ⊔ (X ≫ R) \ ⊥) = S ≫ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.theta_zero_left R S
-- not ported: star_simulation_by_fusion (Freyd.Alg.star_simulation_by_fusion, 10-appendix.typ:471): the statement is `starSimulation`'s, proved there by fusion instead
-- not ported: star_div_prefixed (Freyd.Alg.star_div_prefixed, 06-recursive.typ:515): a step of freyd's division proof of `starTrans`; `starTrans` is proved directly
end Rel.Programs
