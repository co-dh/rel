import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA1_7_Pointfree

/-! # The point-free filter of B&dM §1.7 (`AOP/A1_7_Pointfree.lean`), in Rel

freyd's `filter_pointfree` is `⟨𝟙, L(p)⟩ zip filter(π₂) L(π₁) = filter(p)` for a relation `p : A ⟶ Bool`, with
`filter(q) = concat L(q → τ, nil)`: keep `x` where `q x true`, drop it where `q x false` (both for a relational `q`).
Rel has no Bool object, and needs none: the test is two coreflexives, `dom(K)` (keep) and `dom(D)` (drop), and
`cfilter(K, D)` is the conditional filter as a right fold. Freyd's statement is the instance `β = Bool`, `K = {true}`,
`D = {false}` of `filterPointfree`, which holds at ANY `p : α ⟶ β` and tests `K`, `D` on `β`, overlapping or not.
`zip` is a row (`Prim.den_zip`, truncating as freyd's `czip`). The prelude's `filter(p)` is `cfilter(p, 𝟙 − dom(p))`
on snoc lists, a test with no overlap. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA1_7_Pointfree where
    -- freyd's `filter q = F((q → τ, nil)) concat` as one fold: keep `x` where `dom(K)`, drop it where `dom(D)`
    cfilter(K : A ⟶ C, D : A ⟶ C) : [A] ⟶ [A] ≜ ⦇nil, dom(π₁K)cons ∪ (dom(π₁D)π₂)⦈ʳ
    cond(K : A ⟶ C, D : A ⟶ C, R : A ⟶ B, S : A ⟶ B) : A ⟶ B ≜ dom(K) R ∪ (dom(D) S)
    theorem conditionalComp(K : A ⟶ C, D : A ⟶ C, R : A ⟶ B, S : A ⟶ B, T : B ⟶ E) : cond(K, D, R, S) T = cond(K, D, R T, S T) by Rel.Lang.Tm.conditionalComp_den  -- Freyd.Alg.RelSet.Pointfree.conditional_comp, 01-programs.typ:23
    theorem pairConditional(p : A ⟶ B, K : B ⟶ C, D : B ⟶ C, R : A ⟶ E, S : A ⟶ E) : ⟨𝟙, p⟩ cond(π₂K, π₂D, π₁R, π₁S) = cond(p K, p D, R, S) by Rel.Lang.Tm.pairConditional_den  -- Freyd.Alg.RelSet.Pointfree.pair_conditional, 01-programs.typ:23 (freyd: `R = τ`, `S = nil`, `β = Bool`)
    lean theorem conditionalComp' {A B C E : Obj} (K D : _root_.Rel A.El C.El) (R S : _root_.Rel A.El B.El)
        (T : _root_.Rel B.El E.El) :
        aopA1_7_Pointfree.cond.rel K D R S ≫ T = aopA1_7_Pointfree.cond.rel K D (R ≫ T) (S ≫ T) :=
      Core.Rel.ext fun a e => by
        delta aopA1_7_Pointfree.cond.rel
        constructor
        · rintro ⟨b, ⟨_, hd, hr⟩ | ⟨_, hd, hs⟩, ht⟩
          · exact Or.inl ⟨_, hd, b, hr, ht⟩
          · exact Or.inr ⟨_, hd, b, hs, ht⟩
        · rintro (⟨_, hd, b, hr, ht⟩ | ⟨_, hd, b, hs, ht⟩)
          · exact ⟨b, Or.inl ⟨_, hd, hr⟩, ht⟩
          · exact ⟨b, Or.inr ⟨_, hd, hs⟩, ht⟩
    lean theorem pairConditional' {A B C E : Obj} (p : _root_.Rel A.El B.El) (K D : _root_.Rel B.El C.El)
        (R S : _root_.Rel A.El E.El) :
        Core.Rel.rpair (𝟙 _) p ≫ aopA1_7_Pointfree.cond.rel (X0 := A.prod B) (Core.Rel.graph Prod.snd ≫ K)
            (Core.Rel.graph Prod.snd ≫ D) (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.fst ≫ S) =
          aopA1_7_Pointfree.cond.rel (p ≫ K) (p ≫ D) R S :=
      Core.Rel.ext fun a e => by
        delta aopA1_7_Pointfree.cond.rel
        simp [Core.Rel.rpair, Core.Rel.graph, Core.Rel.comp_apply, Core.Rel.inter_apply, Function.flip_def]
        exact ⟨fun ⟨b, hp, h⟩ => h.imp (fun ⟨⟨c, hk⟩, hr⟩ => ⟨⟨c, b, hp, hk⟩, hr⟩) fun ⟨⟨c, hd⟩, hs⟩ => ⟨⟨c, b, hp, hd⟩, hs⟩,
          fun h => h.elim (fun ⟨⟨c, b, hp, hk⟩, hr⟩ => ⟨b, hp, Or.inl ⟨⟨c, hk⟩, hr⟩⟩) fun ⟨⟨c, b, hp, hd⟩, hs⟩ => ⟨b, hp, Or.inr ⟨⟨c, hd⟩, hs⟩⟩⟩
    theorem zipNatural(R : A ⟶ B, S : A ⟶ C) : ⟨L(R), L(S)⟩ zip = L(⟨R, S⟩) by Rel.Lang.Tm.zipNatural_den  -- Freyd.Alg.RelSet.Pointfree.zip_natural, 01-programs.typ:23
    lean theorem zipNatural' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel A.El C.El) :
        Core.Rel.rpair (Rel.Lang.mapDen R) (Rel.Lang.mapDen S) ≫
            Core.Rel.graph (fun p : List B.El × List C.El => p.1.zip p.2) =
          Rel.Lang.mapDen (B := B.prod C) (Core.Rel.rpair R S) := by
      refine Core.Rel.ext fun xs zs => ?_
      simp only [Core.Rel.comp_apply, Core.Rel.rpair, Core.Rel.graph]
      constructor
      · rintro ⟨⟨ys, ws⟩, ⟨h1, h2⟩, rfl⟩
        obtain ⟨l1, g1⟩ := (Rel.Lang.mapDen_iff _ _ _).1 h1
        obtain ⟨l2, g2⟩ := (Rel.Lang.mapDen_iff _ _ _).1 h2
        refine (Rel.Lang.mapDen_iff _ _ _).2 ⟨by simp [l1, l2], fun t ht ht' => ?_⟩
        simp only [List.getElem_zip]
        exact ⟨g1 t ht (by omega), g2 t ht (by omega)⟩
      · intro h
        obtain ⟨l, g⟩ := (Rel.Lang.mapDen_iff _ _ _).1 h
        refine ⟨⟨zs.map Prod.fst, zs.map Prod.snd⟩, ⟨(Rel.Lang.mapDen_iff _ _ _).2 ⟨by simp [l], fun t ht ht' => ?_⟩,
          (Rel.Lang.mapDen_iff _ _ _).2 ⟨by simp [l], fun t ht ht' => ?_⟩⟩,
          by simpa [List.unzip_eq_map] using (List.zip_unzip zs).symm⟩
        · simpa using (g t ht (by omega)).1
        · simpa using (g t ht (by omega)).2
    -- `cfilter(K, D)` is `cfiltL` on the domains of `K`, `D`: the list form the `zip` law `cfiltL_zip` is stated on
    lean theorem cfilterIff {A C : Obj} (K D : _root_.Rel A.El C.El) :
        ∀ xs ys : List A.El, cfilter K D xs ys ↔ Rel.Lang.cfiltL (fun x => ∃ c, K x c) (fun x => ∃ c, D x c) xs ys
      | [], ys => by
        unfold aopA1_7_Pointfree.cfilter.rel
        rw [Rel.Lang.foldrDen_empty]
        simp [Rel.Lang.cfiltL, Rel.Lang.nilDen, Core.Rel.inter_apply, Core.Rel.comp_apply, Function.flip_def,
          Core.Rel.graph]
      | x :: xs, ys => by
        have ih := cfilterIff K D xs
        unfold aopA1_7_Pointfree.cfilter.rel at ih ⊢
        rw [Rel.Lang.foldrDen_cons]
        simp only [Rel.Lang.cfiltL]
        constructor
        · rintro ⟨u, hu, ⟨_, ⟨rfl, _, rfl, c, h, -⟩, rfl⟩ | ⟨_, ⟨rfl, _, rfl, c, h, -⟩, rfl⟩⟩
          · exact Or.inl ⟨⟨c, h⟩, u, rfl, (ih u).1 hu⟩
          · exact Or.inr ⟨⟨c, h⟩, (ih _).1 hu⟩
        · rintro (⟨⟨c, h⟩, u, rfl, hu⟩ | ⟨⟨c, h⟩, hu⟩)
          · exact ⟨u, (ih u).2 hu, Or.inl ⟨(x, u), ⟨rfl, x, rfl, c, h, x, h, rfl⟩, rfl⟩⟩
          · exact ⟨ys, (ih ys).2 hu, Or.inr ⟨(x, ys), ⟨rfl, x, rfl, c, h, x, h, rfl⟩, rfl⟩⟩
    -- Stronger form of filter_pointfree: any `p : α ⟶ β` with tests `K`, `D` on `β` (freyd: `β = Bool`, `K = {true}`, `D = {false}`)
    theorem filterPointfree(p : A ⟶ B, K : B ⟶ C, D : B ⟶ C) : ⟨𝟙, L(p)⟩ zip cfilter(π₂K, π₂D) L(π₁) = cfilter(p K, p D) by Rel.Lang.Tm.filterPointfree_den  -- Freyd.Alg.RelSet.Pointfree.filter_pointfree, 01-programs.typ:23
    lean theorem filterPointfree' {A B C : Obj} (p : _root_.Rel A.El B.El) (K D : _root_.Rel B.El C.El) :
        Core.Rel.rpair (𝟙 _) (Rel.Lang.mapDen p) ≫ Core.Rel.graph (fun q : List A.El × List B.El => q.1.zip q.2) ≫
            aopA1_7_Pointfree.cfilter.rel (X0 := A.prod B) (Core.Rel.graph Prod.snd ≫ K) (Core.Rel.graph Prod.snd ≫ D) ≫
            Rel.Lang.mapDen (A := A.prod B) (Core.Rel.graph Prod.fst) =
          aopA1_7_Pointfree.cfilter.rel (p ≫ K) (p ≫ D) := by
      refine Core.Rel.ext fun xs ys => ?_
      have h (T : _root_.Rel B.El C.El) : (fun x => ∃ c, (p ≫ T) x c) = fun a => ∃ b, p a b ∧ ∃ c, T b c :=
        funext fun a => propext ⟨fun ⟨c, b, h1, h2⟩ => ⟨b, h1, c, h2⟩, fun ⟨b, h1, c, h2⟩ => ⟨c, b, h1, h2⟩⟩
      have h' (T : _root_.Rel B.El C.El) : (fun q => ∃ c, (Core.Rel.graph Prod.snd ≫ T) q c) =
          fun q : A.El × B.El => ∃ c, T q.2 c :=
        funext fun q => propext ⟨fun ⟨c, _, rfl, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, _, rfl, h⟩⟩
      rw [cfilterIff, h, h, ← Rel.Lang.cfiltL_zip]
      constructor
      · rintro ⟨⟨_, ps⟩, ⟨rfl, hp⟩, _, rfl, qs, hq, hm⟩
        rw [cfilterIff, h' K, h' D] at hq
        exact ⟨ps, qs, (Rel.Lang.mapDen_all2 _ _ _).1 hp, hq, (Rel.Lang.mapDen_all2 _ _ _).1 hm⟩
      · rintro ⟨ps, qs, hp, hq, hm⟩
        rw [← h' K, ← h' D] at hq
        exact ⟨(xs, ps), ⟨rfl, (Rel.Lang.mapDen_all2 _ _ _).2 hp⟩, _, rfl, qs,
          (cfilterIff (A := A.prod B) _ _ _ _).2 hq, (Rel.Lang.mapDen_all2 _ _ _).2 hm⟩
    -- not ported: nil_list (Freyd.Alg.RelSet.Pointfree.nil_list, 01-programs.typ:23): `nil F(R) = nil` does not match the elaborated cast-prim form of `nil` (A5_5_TypeFunctor); filterPointfree does not use it (its proof is one list induction)
    -- not ported: zip_laxNatural_left, zip_laxNatural_right, conditional_τ_laxNatural, conditional_outl_τ_laxNatural, filter_outr_laxNatural (Freyd.Alg.RelSet.Pointfree.*, 01-programs.typ:23): laxNatural over a relator (A5_7: not portable)
    -- not ported: filter_pointfree_step1 .. filter_pointfree_step10 (Freyd.Alg.RelSet.Pointfree.filter_pointfree_step*, 01-programs.typ:23): each is one rewrite of freyd's definition `F(cond) concat`; `cfilter` is the fold, so steps 1 and 10 would be the theorem `cfilter = F(cond) concat` (concat a prelude call); filterPointfree is proved directly by `cfiltL_zip`

end Rel.Programs
