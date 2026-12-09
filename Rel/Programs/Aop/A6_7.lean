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
    theorem preorderPrefixed(R : A ⟶ A, X : A ⟶ A) if h1 : 𝟙 ⊑ X, h2 : X X ⊑ X, h3 : R ⊑ X then 𝟙 ∪ (R X) ⊑ X := calc
      𝟙 ∪ (R X)
        ⊑ := h3
      𝟙 ∪ (X X)
        ⊑ := h2
      𝟙 ∪ X
        ⊑ := h1 by exact sup_le h le_rfl
      X
    -- Freyd.Alg.star_le_of_preorder, 06-recursive.typ:531
    theorem starLeOfPreorder(R : A ⟶ A, X : A ⟶ A) if 𝟙 ⊑ X, X X ⊑ X, R ⊑ X then star(R) ⊑ X := calc
      star(R)
        ⊑ := starLePrefixed(R, X)
      X
    -- Freyd.Alg.star_simulation_step, 09-dynamic.typ:450
    theorem starSimulationStep(A : E ⟶ E, B : D ⟶ E, C : D ⟶ D) if h : B A ⊑ C B then (star(C) B) A ⊑ star(C) B := calc
      (star(C) B) A
        ⊑ := h
      star(C) C B
        ⊑ := leStar(C)
      star(C) star(C) B
        ⊑ := starTrans(C)
      star(C) B
    -- the premise of `starLePrefixed` in `starSimulation`: `B \ (star(C) B)` is a prefixed point of star(A)'s body
    theorem starSimulationPrefixed(A : E ⟶ E, B : D ⟶ E, C : D ⟶ D) if h : B A ⊑ C B then 𝟙 ∪ (A (B \ (star(C) B))) ⊑ B \ (star(C) B) := calc
      𝟙 ∪ (A (B \ (star(C) B)))
        ⊑ := h by simp only [Lang.Tm.den, Lang.Tm.argDen, Lang.ldivDen_id, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self, Relation.eq_comp] at h ⊢; erw [Lang.Prim.den_star]; refine (Core.Rel.galois_ldiv _ _ _).1 ?_; dsimp only; rw [Core.Rel.comp_union, Relation.comp_eq]; refine sup_le (by simpa only [Relation.eq_comp] using Lang.comp_le' (Lang.id_le_cstar _) (le_refl _)) ?_; rw [← Relation.comp_assoc]; refine (Lang.comp_le' h le_rfl).trans ?_; rw [Relation.comp_assoc]; refine (Lang.comp_le' le_rfl ((Core.Rel.galois_ldiv _ _ _).2 le_rfl)).trans ?_; rw [← Relation.comp_assoc]; exact Lang.comp_le' ((Lang.comp_le' (Lang.le_cstar _) le_rfl).trans (Lang.cstar_trans _)) le_rfl
      B \ (star(C) B)
    -- Freyd.Alg.star_simulation, 09-dynamic.typ:450
    theorem starSimulation(A : E ⟶ E, B : D ⟶ E, C : D ⟶ D) if h : B A ⊑ C B then B star(A) ⊑ star(C) B := calc
      B star(A)
        ⊑ := starLePrefixed(A, B \ (star(C) B))
      B (B \ (star(C) B))
        ⊑ := leftDivCompLe(B, star(C) B)
      star(C) B
    -- Freyd.Alg.comp_star_body_le, 10-appendix.typ:470
    theorem compStarBodyLe(A : E ⟶ E, B : D ⟶ E, C : D ⟶ D, Z : E ⟶ E) if h : B A ⊑ C B then B (𝟙 ∪ (A Z)) ⊑ B ∪ (C (B Z)) := calc
      B (𝟙 ∪ (A Z))
        ⊑ := h by simp only [Lang.Tm.den, Core.Rel.comp_union, Relation.comp_eq] at h ⊢; exact sup_le_sup_left (by rw [← Relation.comp_assoc, ← Relation.comp_assoc]; exact Lang.comp_le' h le_rfl) _
      B ∪ (C (B Z))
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
    theorem lamStar(R : A ⟶ A) if dom(Λ(R star(R))) = 𝟙 then Λ(star(R)) = ⟨Λ(𝟙), Λ(R star(R))⟩ cup := calc
      Λ(star(R))
        = := starFix(R)
      Λ(𝟙 ∪ (R star(R)))
        = := lamUnion(𝟙, R star(R))
      ⟨Λ(𝟙), Λ(R star(R))⟩ cup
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
    lean theorem preorderPrefixed' {A : Obj} (R X : _root_.Rel A.El A.El) (h1 : 𝟙 A.El ≤ X) (h2 : X ≫ X ≤ X) (h3 : R ≤ X) :
        𝟙 A.El ⊔ R ≫ X ≤ X :=
      Rel.Lang.preorder_prefixed h1 h2 h3
    lean theorem starLeOfPreorder' {A : Obj} (R X : _root_.Rel A.El A.El) (h1 : 𝟙 A.El ≤ X) (h2 : X ≫ X ≤ X) (h3 : R ≤ X) :
        prelude.star.rel (𝟙 A.El) R ≤ X := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.cstar_le_of_preorder h1 h2 h3
    lean theorem starSimulationStep' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (h : B ≫ A ≤ C ≫ B) : (prelude.star.rel (𝟙 D.El) C ≫ B) ≫ A ≤ prelude.star.rel (𝟙 D.El) C ≫ B := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.cstar_simulation_step h
    lean theorem starSimulationPrefixed' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (h : B ≫ A ≤ C ≫ B) :
        𝟙 E.El ⊔ A ≫ Core.Rel.ldiv B (prelude.star.rel (𝟙 D.El) C ≫ B) ≤ Core.Rel.ldiv B (prelude.star.rel (𝟙 D.El) C ≫ B) := by
      rw [aopA6_7.starCstar']
      refine (Core.Rel.galois_ldiv _ _ _).1 ((Rel.Lang.comp_star_body_le h _).trans (sup_le ?_ ?_))
      · exact fun a b hB => ⟨a, Rel.Lang.id_le_cstar C a a rfl, hB⟩
      · refine (Core.Rel.comp_mono le_rfl ((Core.Rel.galois_ldiv _ _ _).2 le_rfl)).trans ?_
        rw [← Relation.comp_assoc]; exact Core.Rel.comp_mono (Rel.Lang.comp_cstar_le C) le_rfl
    lean theorem starSimulation' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (h : B ≫ A ≤ C ≫ B) : B ≫ prelude.star.rel (𝟙 E.El) A ≤ prelude.star.rel (𝟙 D.El) C ≫ B := by
      rw [aopA6_7.starCstar', aopA6_7.starCstar']; exact Rel.Lang.cstar_simulation h
    lean theorem compStarBodyLe' {D E : Obj} (A : _root_.Rel E.El E.El) (B : _root_.Rel D.El E.El) (C : _root_.Rel D.El D.El)
        (Z : _root_.Rel E.El E.El) (h : B ≫ A ≤ C ≫ B) : B ≫ (𝟙 E.El ⊔ A ≫ Z) ≤ B ⊔ C ≫ (B ≫ Z) :=
      Rel.Lang.comp_star_body_le h Z
    lean theorem thetaZeroLeft' {A B : Obj} (R : _root_.Rel A.El A.El) (S : _root_.Rel B.El A.El) :
        ⊥ ⊔ Core.Rel.mu (fun X => S ⊔ (X ≫ R) \ ⊥) = S ≫ prelude.star.rel (𝟙 A.El) R := by
      rw [aopA6_7.starCstar']; exact Rel.Lang.theta_zero_left R S
    lean theorem thetaZeroRight' {A B : Obj} (R : _root_.Rel A.El A.El) (P : _root_.Rel B.El A.El) :
        P ⊔ Core.Rel.mu (fun X => ⊥ ⊔ (X ≫ R) \ P) = P :=
      Rel.Lang.theta_zero_right R P
    lean theorem lamStar' {A : Obj} (R : _root_.Rel A.El A.El)
        (h : dom (Rel.Lang.lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        Rel.Lang.lamDen (prelude.star.rel (𝟙 A.El) R) ≫ Rel.Lang.elemsDen° =
          Core.Rel.rpair (Rel.Lang.lamDen (𝟙 A.El) ≫ Rel.Lang.elemsDen°)
            (Rel.Lang.lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ Rel.Lang.elemsDen°) ≫ prelude.cup.rel (X0 := A) := by
      have hf := prelude.starFix' (𝟙 A.El) R
      rw [Relation.eq_comp] at hf
      conv_lhs => rw [← hf]
      exact prelude.lamUnion' _ _ ((Rel.Lang.lamSet_dom _).2 fun a => ⟨[a], fun c (e : a = c) => e ▸ List.mem_singleton_self a⟩) h
-- not ported: star_simulation_by_fusion (Freyd.Alg.star_simulation_by_fusion, 10-appendix.typ:471): the statement is `starSimulation`'s, proved there by fusion instead
-- not ported: star_div_prefixed (Freyd.Alg.star_div_prefixed, 06-recursive.typ:515): a step of freyd's division proof of `starTrans`; `starTrans` is proved directly
end Rel.Programs
