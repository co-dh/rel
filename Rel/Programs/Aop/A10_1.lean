import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA10_1

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA10_1 where
    -- Freyd.Alg.greedy_dp_lower, 10-greedy.typ:39. Stronger form: `H : α ⟶ β` replaces `⦇h⦈ ⦇T⦈°` (the list relator `F(R)` for freyd's `F`, `T : [α] ⟶ α`), with only `T° F(H) h ⊑ H`; `est(R)` is freyd's `est(R ∪ 𝟙)`
    theorem greedyDpLower(T : [A] ⟶ A, h : [B] ⟶ B, H : A ⟶ B, Q : [A] ⟶ [A], R : B ⟶ B) if T° L(H) h ⊑ H then Λ(T°) elems est(Q) L(Λ(H) elems est(R)) h ⊑ H by Rel.Lang.Tm.greedyDpLower_den
    -- Freyd.Alg.greedy_dp_upper, 10-greedy.typ:40. Stronger form: `H ⊑ T° F(H) h` for any `H`, `h` simple (freyd: a map), and freyd's `≤`, `Q` are `R ∪ 𝟙`, `Q ∪ 𝟙` (the prelude's `est`); the goal is freyd's `≤°` = `R° ∪ 𝟙`
    theorem greedyDpUpper(T : [A] ⟶ A, h : [B] ⟶ B, H : A ⟶ B, Q : [A] ⟶ [A], R : B ⟶ B) if H ⊑ T° L(H) h, h° h ⊑ 𝟙, L(R ∪ 𝟙) h ⊑ h (R ∪ 𝟙), (R ∪ 𝟙)(R ∪ 𝟙) ⊑ R ∪ 𝟙, (Q ∪ 𝟙) L(H) h ⊑ L(H) h (R ∪ 𝟙) then H° Λ(T°) elems est(Q) L(Λ(H) elems est(R)) h ⊑ R° ∪ 𝟙 by Rel.Lang.Tm.greedyDpUpper_den
    -- Freyd.Alg.RelSet.greedy_disjoint_ranges, 10-greedy.typ:47; `Q₁ + Q₂` is `[Q₁ inl, Q₂ inr]`, `[V₁,V₂]°` elaborates to `V₁° inl ∪ V₂° inr`
    theorem greedyDisjointRanges(V₁ : A ⟶ C, V₂ : B ⟶ C, U₁ : A ⟶ D, U₂ : B ⟶ D, Q₁ : A ⟶ A, Q₂ : B ⟶ B) if V₂ V₁° = 𝟘 then Λ([V₁, V₂]°) elems est([Q₁ inl, Q₂ inr]) [U₁, U₂] = (ran(V₁) Λ(V₁°) elems est(Q₁) U₁) ∪ (ran(V₂) Λ(V₂°) elems est(Q₂) U₂) by Rel.Lang.Tm.greedyDisjointRanges_den
    lean theorem greedyDpLower' {A B : Obj} (T : _root_.Rel A.arr.El A.El) (h : _root_.Rel B.arr.El B.El)
        (H : _root_.Rel A.El B.El) (Q : _root_.Rel A.arr.El A.arr.El) (R : _root_.Rel B.El B.El)
        (hH : (T° ≫ Rel.Lang.listRelator.map H) ≫ h ≤ H) :
        ((Rel.Lang.lamDen T° ≫ prelude.est.rel (X0 := A.arr) Q) ≫
          Rel.Lang.listRelator.map (Rel.Lang.lamDen H ≫ prelude.est.rel R)) ≫ h ≤ H := by
      simp only [← Rel.Lang.mapDen_eq_listRelator] at hH ⊢
      exact Rel.Lang.greedyDpLower_core T h H _ _ (fun xs c hc => ((prelude.est_rel_iff Q xs c).1 hc).1)
        (fun xs c hc => ((prelude.est_rel_iff R xs c).1 hc).1) hH
    lean theorem greedyDpUpper' {A B : Obj} (T : _root_.Rel A.arr.El A.El) (h : _root_.Rel B.arr.El B.El)
        (H : _root_.Rel A.El B.El) (Q : _root_.Rel A.arr.El A.arr.El) (R : _root_.Rel B.El B.El)
        (hfix : H ≤ (T° ≫ Rel.Lang.listRelator.map H) ≫ h) (hs : h° ≫ h ≤ 𝟙 B.El)
        (hp : Rel.Lang.listRelator.map (R ⊔ 𝟙 _) ≫ h ≤ h ≫ (R ⊔ 𝟙 _))
        (htr : (R ⊔ 𝟙 _) ≫ (R ⊔ 𝟙 _) ≤ R ⊔ 𝟙 _)
        (hQ : ((Q ⊔ 𝟙 _) ≫ Rel.Lang.listRelator.map H) ≫ h ≤ (Rel.Lang.listRelator.map H ≫ h) ≫ (R ⊔ 𝟙 _)) :
        (((H° ≫ Rel.Lang.lamDen T°) ≫ prelude.est.rel (X0 := A.arr) Q) ≫
          Rel.Lang.listRelator.map (Rel.Lang.lamDen H ≫ prelude.est.rel R)) ≫ h ≤ R° ⊔ 𝟙 _ := by
      simp only [← Rel.Lang.mapDen_eq_listRelator] at hfix hp hQ ⊢
      have ex {X : Obj} (S : _root_.Rel X.El X.El) (xs c) (hc : prelude.est.rel S xs c) :
          c ∈ xs ∧ ∀ a ∈ xs, c = a ∨ S c a :=
        ((prelude.est_rel_iff S xs c).1 hc).imp_right fun h a ha => (h a ha).symm
      refine Rel.Lang.greedyDpUpper_core T h H Q R _ _ (ex Q) (ex R) hfix (fun ms y y' h1 h2 => hs y y' ⟨ms, h1, h2⟩)
        (fun ms ls z hm hh => hp ms z ⟨ls, hm, hh⟩) (fun x y z h1 h2 => htr x z ⟨y, h1, h2⟩) (fun l0 l z hq hh => ?_)
      obtain ⟨ls, hFH, hh'⟩ := hh
      obtain ⟨b, ⟨ls0, hH, hh1⟩, hr⟩ := hQ l0 z ⟨ls, ⟨l, hq, hFH⟩, hh'⟩
      exact ⟨ls0, b, hH, hh1, hr⟩
    -- `[V₁,V₂]°` is `(junc V₁ V₂)°`, `Q₁ + Q₂` is `junc (Q₁ inl) (Q₂ inr)`, `ran(V)` is `𝟙 ⊓ V° V`
    lean theorem greedyDisjointRanges' {A B C D : Obj} (V₁ : _root_.Rel A.El C.El) (V₂ : _root_.Rel B.El C.El)
        (U₁ : _root_.Rel A.El D.El) (U₂ : _root_.Rel B.El D.El) (Q₁ : _root_.Rel A.El A.El) (Q₂ : _root_.Rel B.El B.El)
        (hd : V₂ ≫ V₁° = ⊥) :
        (Rel.Lang.lamDen (B := A.sum B) (Core.Rel.junc V₁ V₂)° ≫
          prelude.est.rel (X0 := A.sum B) (Core.Rel.junc (Q₁ ≫ Core.Rel.inl) (Q₂ ≫ Core.Rel.inr))) ≫ Core.Rel.junc U₁ U₂ =
        (((𝟙 C.El ⊓ V₁° ≫ V₁) ≫ Rel.Lang.lamDen V₁°) ≫ prelude.est.rel Q₁) ≫ U₁ ⊔
          (((𝟙 C.El ⊓ V₂° ≫ V₂) ≫ Rel.Lang.lamDen V₂°) ≫ prelude.est.rel Q₂) ≫ U₂ := by
      have ex {X : Obj} (S : _root_.Rel X.El X.El) (xs c) : prelude.est.rel S xs c ↔ c ∈ xs ∧ ∀ a ∈ xs, c = a ∨ S c a :=
        (prelude.est_rel_iff S xs c).trans (and_congr_right fun _ => forall₂_congr fun _ _ => or_comm)
      refine Rel.Lang.greedyDisjoint_core V₁ V₂ U₁ U₂ Q₁ Q₂ _ _ _ _ _ _ _ _ (fun a t => ?_) (fun t z => ?_)
        (fun s t => ?_) (ex _) (ex Q₁) (ex Q₂) (fun a w => ?_) (fun a w => ?_) fun a x y h1 h2 => ?_
      · simp only [Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip, Pi.sup_apply, sup_Prop_eq,
          Core.Rel.comp_apply]
        constructor
        · rintro (⟨x, rfl, h⟩ | ⟨y, rfl, h⟩)
          · exact .inl ⟨x, h, rfl⟩
          · exact .inr ⟨y, h, rfl⟩
        · rintro (⟨x, h, rfl⟩ | ⟨y, h, rfl⟩)
          · exact .inl ⟨x, rfl, h⟩
          · exact .inr ⟨y, rfl, h⟩
      · simp only [Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip, Pi.sup_apply, sup_Prop_eq,
          Core.Rel.comp_apply]
      · simp only [Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip, Pi.sup_apply, sup_Prop_eq,
          Core.Rel.comp_apply]
        constructor
        · rintro (⟨x, hs, y, hq, ht⟩ | ⟨x, hs, y, hq, ht⟩)
          · exact .inl ⟨x, y, hs, ht, hq⟩
          · exact .inr ⟨x, y, hs, ht, hq⟩
        · rintro (⟨x, y, hs, ht, hq⟩ | ⟨x, y, hs, ht, hq⟩)
          · exact .inl ⟨x, hs, y, hq, ht⟩
          · exact .inr ⟨x, hs, y, hq, ht⟩
      · exact ⟨fun ⟨e, m, h, _⟩ => ⟨e, m, h⟩, fun ⟨e, m, h⟩ => ⟨e, m, h, e ▸ h⟩⟩
      · exact ⟨fun ⟨e, m, h, _⟩ => ⟨e, m, h⟩, fun ⟨e, m, h⟩ => ⟨e, m, h, e ▸ h⟩⟩
      · have h3 : (V₂ ≫ V₁°) y x := ⟨a, h2, h1⟩
        rw [hd] at h3
        exact h3


-- not ported: greedy_dp, greedy_dp_prefixed, greedy_dp_step1 (Freyd.Alg, 10-greedy.typ:16): `mu (fun X : A ⟶ B => Λ(T°) est(Q) F.map X h)` and `M T h ≤` need the initial algebra of a base functor (`⦇T⦈`, `⦇h⦈`, `hylo_fixed`), not the list relator, and `mu` over a Lean function; the two halves greedyDpLower, greedyDpUpper above are the content
-- not ported: greedy_dp_of_birelator (Freyd.Alg, 10-greedy.typ): over a variable `BiRelator G`; no relator parameter exists
-- not ported: est_le_eps, powerRel_inl_est, powerRel_inr_est, est_ran_split, union_le, union_mono (Freyd.Alg, 10-greedy.typ): `est_le_eps` is `estP_iff`'s first conjunct (inlined in greedyDpLower_core); `powerRel` has no closed Rel term (A5_4); `est_ran_split` is the left-to-right half of greedyDisjointRanges' proof; `union_le`/`union_mono` are `RelSet` lattice facts
-- not ported: greedy_dp_arms (Freyd.Alg.RelSet.SL, 10-greedy.typ): the snoc-list functor `F L E` with `arm₁`, `arm₂`, `armQ₁`, `armQ₂` and `rprodMap`, and `mu` over `Λ(…) est(…)` of the model objects

end Rel.Programs
