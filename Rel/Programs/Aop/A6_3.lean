import Rel.Programs.Prelude
import Rel.Programs.Aop.A5_3
import Rel.Programs.Aop.A5_5_Leaf
import Rel.Programs.Aop.S2_30
import Rel.Lang.Laws.AopS2_30
import Rel.Lang.Laws.AopA6_3

/-! # Hylomorphisms of freyd §6.3 (`AOP/A6_3.lean`), in Rel

At the list datatype `α = [nil, snoc]` the algebras are `T = [e, S]` and `h = [e', S']`, `⦇T⦈` is the prelude's `⦇e, S⦈`,
`H = ⦇T⦈°⦇h⦈`, and the body `T° F(X) h` is `e°e' ∪ (S°(X×𝟙)S')`. Each row holds for every pair of algebras on the list. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopA5_3 Rel.Programs.aopA5_5_Leaf Rel.Programs.aopS2_30 in
rel_program aopA6_3 where
    -- Freyd.Alg.hylo_fixed, 06-recursive.typ:120, 09-dynamic.typ:88
    theorem hyloFixed(e : 1 ⟶ B, S : B×A ⟶ B, e' : 1 ⟶ C, S' : C×A ⟶ C) : e°e' ∪ (S°((⦇e, S⦈° ⦇e', S'⦈)×𝟙)S') = ⦇e, S⦈° ⦇e', S'⦈ := calc
      e°e' ∪ (S°((⦇e, S⦈° ⦇e', S'⦈)×𝟙)S')
        = := juncRecipJunc(e, (⦇e, S⦈×𝟙)S, e', (⦇e', S'⦈×𝟙)S') by simp only [Lang.Tm.den, Lang.Tm.argDen, Lang.Val.bind, Nat.reduceEqDiff, reduceIte, ↓reduceDIte, and_self, Lang.Tm.oneV_uni_cast_den rfl, Core.Rel.rpair_fst_snd, Core.Rel.inl_inr_union, Relation.eq_comp, Relation.comp_eq, Relation.flip_comp, Relation.comp_assoc] at h ⊢; erw [Lang.Prim.den_domRow_id rfl rfl]; simp only [Lang.flip_eq_den, Lang.junc_flip_den, Lang.rpair_fst_comp_den, Relation.flip_comp, Relation.comp_assoc, Relation.eq_comp] at ⊢; exact h.symm
      [e, (⦇e, S⦈×𝟙)S]° [e', (⦇e', S'⦈×𝟙)S']
        = := relCataMapAlgCancel(e, S)
      ([nil, snoc] ⦇e, S⦈)° [e', (⦇e', S'⦈×𝟙)S']
        = := relCataMapAlgCancel(e', S')
      ([nil, snoc] ⦇e, S⦈)° ([nil, snoc] ⦇e', S'⦈)
        = := juncRecipJunc(nil, snoc, nil, snoc) by simp only [Lang.Tm.den, Lang.Tm.argDen, Lang.Tm.oneV_uni_cast_den rfl, Core.Rel.rpair_fst_snd, Core.Rel.inl_inr_union, Relation.eq_comp, Relation.comp_eq, Relation.flip_comp, Relation.comp_assoc] at ⊢; erw [Lang.Prim.den_domRow_id rfl rfl]; simp only [Lang.flip_eq_den, Relation.eq_comp] at ⊢; erw [Lang.Tm.nil_snoc_recip_comp_den ρ]
      ⦇e, S⦈° ⦇e', S'⦈
    theorem hyloLeOfPrefixed(e : 1 ⟶ B, S : B×A ⟶ B, e' : 1 ⟶ C, S' : C×A ⟶ C, X : B ⟶ C) if h : e°e' ∪ (S°(X×𝟙)S') ⊑ X then ⦇e, S⦈° ⦇e', S'⦈ ⊑ X := calc
      ⦇e, S⦈° ⦇e', S'⦈
        ⊑ := h by simp only [Lang.Tm.den, Lang.Tm.argDen, Relation.eq_comp] at h ⊢; erw [Lang.ldivDen_id, Lang.Prim.den_ranRow, Lang.Prim.den_ranRow]; refine Lang.comp_le' le_rfl (Lang.foldDen_le_of_prefixed fun xs c hstep => ?_); simp only [Lang.foldStep, Core.Rel.union_apply, Core.Rel.comp_apply, Core.Rel.corefl, Core.Rel.inter_apply, Function.flip_def, Core.Rel.graph, Core.Rel.rprodMap] at hstep; simp only [Core.Rel.ldiv_apply, Function.flip_def]; intro b hb; have hbc := h b c; simp only [Core.Rel.union_apply, Core.Rel.comp_apply, Function.flip_def, Core.Rel.rpair, Core.Rel.graph] at hbc; rcases hstep with ⟨_, ⟨rfl, rfl⟩, _, _, rfl, _, ⟨rfl, n, hn, _⟩, _⟩ | ⟨⟨ys, y⟩, rfl, ⟨c', z⟩, ⟨hc', rfl⟩, hS'⟩; { have hb0 := (Lang.foldDen_empty _ _ b).1 hb; simp only [Core.Rel.inter_apply, Core.Rel.comp_apply] at hb0; obtain ⟨_, rfl, m, hm, _⟩ := hb0; cases m; cases n; exact hbc (Or.inl ⟨(), hm, hn⟩) }; { obtain ⟨b', hb', hS⟩ := (Lang.foldDen_snoc _ _ ys y b).1 hb; exact hbc (Or.inr ⟨(c', y), ⟨(b', y), hS, ⟨b', rfl, hc' b' hb'⟩, ⟨y, rfl, rfl⟩⟩, hS'⟩) }
      ⦇e, S⦈° (⦇e, S⦈° \ X)
        ⊑ := leftDivCompLe(⦇e, S⦈°, X)
      X
    theorem relCataAlpha : ⦇nil, snoc⦈ = 𝟙 by Rel.Lang.Tm.fold_nil_snoc_den  -- Freyd.Alg.relCata_alpha, 02-categories.typ:84
    lean theorem hyloFixed' {A B C : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod B A).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (S' : _root_.Rel (Obj.prod C A).El C.El) :
        e° ≫ e' ⊔ S° ≫ Core.Rel.rprodMap ((Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S)° ≫ Rel.Lang.foldDen (𝟙 _ ⊓ e'° ≫ e') S') (𝟙 _) ≫ S' =
          (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S)° ≫ Rel.Lang.foldDen (𝟙 _ ⊓ e'° ≫ e') S' :=
      Rel.Lang.hylo_fold_fix e S e' S'
    lean theorem hyloLeOfPrefixed' {A B C : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod B A).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (S' : _root_.Rel (Obj.prod C A).El C.El) (X : _root_.Rel B.El C.El)
        (h : e° ≫ e' ⊔ S° ≫ Core.Rel.rprodMap X (𝟙 _) ≫ S' ≤ X) :
        (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S)° ≫ Rel.Lang.foldDen (𝟙 _ ⊓ e'° ≫ e') S' ≤ X :=
      Rel.Lang.hylo_fold_le e S e' S' X h
    lean theorem relCataAlpha' {A : Obj} :
        Rel.Lang.foldDen (𝟙 _ ⊓ (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El))° ≫ Rel.Lang.nilDen)
          (Core.Rel.graph fun p : List A.El × A.El => p.1 ++ [p.2]) = 𝟙 _ :=
      Rel.Lang.foldDen_nil_snoc fun w => (Rel.Lang.ranSeed_core_iff _ w).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

-- not ported: hylo_body_coprod (Freyd.Alg.hylo_body_coprod, 06-recursive.typ:135): element quantifier ∀/∃ in the statement
-- not ported: hylo_eq_mu (Freyd.Alg.hylo_eq_mu, 06-recursive.typ:123): `μ` of a Lean function `fun X => S° ≫ F(X) ≫ R`, which the language does not state; its two halves are `hyloFixed` and `hyloLeOfPrefixed`
-- not ported: hylo_eq_mu_coprod (Freyd.Alg.hylo_eq_mu_coprod, 06-recursive.typ:137): element quantifier ∀/∃ in the statement
end Rel.Programs
