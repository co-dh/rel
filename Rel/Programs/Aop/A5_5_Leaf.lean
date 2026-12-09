import Rel.Programs.Prelude
import Rel.Lang.Laws.AopS2_10
import Rel.Lang.Laws.AopA5_5_Leaf
import Rel.Lang.Laws.AopS2_40

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA5_5_Leaf where
    -- Freyd.Alg.pair_relCata_eq_relCata_pair, 03-applications.typ:37
    theorem pairRelCataEqRelCataPair(e : 1 ⟶ A, S : A×C ⟶ A, e2 : 1 ⟶ B, S2 : B×C ⟶ B) : ⟨⦇e,S⦈,⦇e2,S2⦈⟩ = ⦇⟨e,e2⟩, ⟨⟨π₁π₁,π₂⟩S, ⟨π₁π₂,π₂⟩S2⟩⦈ by Rel.Lang.Tm.pair_relCata_eq_relCata_pair_den
    lean theorem pairRelCataEqRelCataPair' {A B C : Obj} (e : _root_.Rel Obj.one.El A.El)
        (S : _root_.Rel (A.prod C).El A.El) (e2 : _root_.Rel Obj.one.El B.El) (S2 : _root_.Rel (B.prod C).El B.El) :
        Core.Rel.rpair (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S) (Rel.Lang.foldDen (𝟙 _ ⊓ e2° ≫ e2) S2) =
          Rel.Lang.foldDen (V := A.prod B) (𝟙 _ ⊓ (Core.Rel.rpair e e2)° ≫ Core.Rel.rpair e e2)
            (Core.Rel.rpair (Core.Rel.graph (fun p : (A.El × B.El) × C.El => (p.1.1, p.2)) ≫ S)
              (Core.Rel.graph (fun p : (A.El × B.El) × C.El => (p.1.2, p.2)) ≫ S2)) := by
      refine Core.Rel.ext fun xs ⟨x, y⟩ => ?_
      obtain ⟨l, rfl⟩ : ∃ l, xs = List.reverse l := ⟨xs.reverse, (List.reverse_reverse xs).symm⟩
      induction l generalizing x y with
      | nil =>
        show Rel.Lang.foldDen _ _ [] x ∧ Rel.Lang.foldDen _ _ [] y ↔ Rel.Lang.foldDen (V := A.prod B) _ _ [] (x, y)
        rw [Rel.Lang.foldDen_empty, Rel.Lang.foldDen_empty, Rel.Lang.foldDen_empty]
        simp only [Core.Rel.inter_apply, Core.Rel.comp_apply, Core.Rel.rpair, Function.flip_def]
        constructor
        · rintro ⟨⟨_, rfl, ⟨⟩, h, -⟩, ⟨_, rfl, ⟨⟩, h', -⟩⟩
          exact ⟨_, rfl, (), ⟨h, h'⟩, h, h'⟩
        · rintro ⟨_, rfl, ⟨⟩, -, h, h'⟩
          exact ⟨⟨_, rfl, (), h, h⟩, _, rfl, (), h', h'⟩
      | cons a L ih =>
        rw [List.reverse_cons]
        show Rel.Lang.foldDen _ _ (L.reverse ++ [a]) x ∧ Rel.Lang.foldDen _ _ (L.reverse ++ [a]) y ↔ _
        rw [Rel.Lang.foldDen_snoc, Rel.Lang.foldDen_snoc, Rel.Lang.foldDen_snoc]
        simp only [Core.Rel.rpair, Core.Rel.comp_apply, Core.Rel.graph]
        constructor
        · rintro ⟨⟨u₁, h₁, s₁⟩, ⟨u₂, h₂, s₂⟩⟩
          exact ⟨(u₁, u₂), (ih u₁ u₂).1 ⟨h₁, h₂⟩, ⟨_, rfl, s₁⟩, ⟨_, rfl, s₂⟩⟩
        · rintro ⟨⟨u₁, u₂⟩, hu, ⟨_, rfl, s₁⟩, ⟨_, rfl, s₂⟩⟩
          obtain ⟨h₁, h₂⟩ := (ih u₁ u₂).2 hu
          exact ⟨⟨u₁, h₁, s₁⟩, ⟨u₂, h₂, s₂⟩⟩
    -- Freyd.Alg.relCata_mapAlg_cancel, 05-datatypes.typ:471 (stated at the list functor 1+X×E)
    theorem relCataMapAlgCancel(e : 1 ⟶ A, S : A×C ⟶ A) : [nil, snoc] ⦇e,S⦈ = [e, (⦇e,S⦈ × 𝟙) S] by Rel.Lang.Tm.relCata_mapAlg_cancel_den
    lean theorem relCataMapAlgCancel' {A C : Obj} (e : _root_.Rel Obj.one.El A.El) (S : _root_.Rel (A.prod C).El A.El) :
        Core.Rel.junc Rel.Lang.nilDen (Core.Rel.graph fun p : List C.El × C.El => p.1 ++ [p.2]) ≫
            Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S =
          Core.Rel.junc e (Core.Rel.rprodMap (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S) (𝟙 _) ≫ S) := by
      refine Core.Rel.ext fun s w => ?_
      rcases s with u | ⟨xs, a⟩
      · rw [Rel.Lang.junc_inl, Core.Rel.comp_apply]
        simp only [Rel.Lang.junc_inl, Rel.Lang.nilDen, Core.Rel.graph, exists_eq_left]
        rw [Rel.Lang.foldDen_empty]
        simp only [Core.Rel.inter_apply, Core.Rel.comp_apply, Function.flip_def]
        exact ⟨fun ⟨_, rfl, ⟨⟩, _, h⟩ => h, fun h => ⟨w, rfl, (), h, h⟩⟩
      · rw [Rel.Lang.junc_inr, Core.Rel.comp_apply]
        simp only [Rel.Lang.junc_inr, Core.Rel.graph, exists_eq_left]
        rw [Rel.Lang.foldDen_snoc]
        simp only [Core.Rel.comp_apply, Core.Rel.rprodMap, Prod.exists]
        exact ⟨fun ⟨u, hu, hs⟩ => ⟨u, a, ⟨hu, rfl⟩, hs⟩, fun ⟨u, _, ⟨hu, rfl⟩, hs⟩ => ⟨u, hu, hs⟩⟩
    -- Freyd.Alg.relCata_pair_beta, 03-applications.typ:63
    theorem relCataPairBeta(R : A ⟶ B, S : A ⟶ C) if dom(S) = 𝟙 then ⟨R,S⟩ π₁ = R by Rel.Lang.Tm.relCata_pair_beta_den
    lean theorem relCataPairBeta' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel A.El C.El)
        (h : dom S = 𝟙 A.El) : Core.Rel.rpair R S ≫ Core.Rel.graph Prod.fst = R :=
      Core.Rel.ext fun a b => ⟨fun ⟨_, ⟨hr, _⟩, e⟩ => e ▸ hr, fun hr =>
        let ⟨c, hc⟩ := Rel.Lang.entire_of_dom_eq ((domDef' S).symm.trans h) a; ⟨(b, c), ⟨hr, hc⟩, rfl⟩⟩
    -- Freyd.Alg.pair_relCata_hom, 03-applications.typ:43 (stated at the list functor 1+X×E)
    theorem pairRelCataHom(e : 1 ⟶ A, S : A×C ⟶ A, e2 : 1 ⟶ B, S2 : B×C ⟶ B) : [nil, snoc] ⟨⦇e,S⦈,⦇e2,S2⦈⟩ = [⟨e,e2⟩, (⟨⦇e,S⦈,⦇e2,S2⦈⟩ × 𝟙) ⟨⟨π₁π₁,π₂⟩S, ⟨π₁π₂,π₂⟩S2⟩] by Rel.Lang.Tm.pair_relCata_hom_den
    lean theorem pairRelCataHom' {A B C : Obj} (e : _root_.Rel Obj.one.El A.El) (S : _root_.Rel (A.prod C).El A.El)
        (e2 : _root_.Rel Obj.one.El B.El) (S2 : _root_.Rel (B.prod C).El B.El) :
        Core.Rel.junc Rel.Lang.nilDen (Core.Rel.graph fun p : List C.El × C.El => p.1 ++ [p.2]) ≫
            Core.Rel.rpair (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S) (Rel.Lang.foldDen (𝟙 _ ⊓ e2° ≫ e2) S2) =
          Core.Rel.junc (Core.Rel.rpair e e2) (Core.Rel.rprodMap
            (Core.Rel.rpair (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S) (Rel.Lang.foldDen (𝟙 _ ⊓ e2° ≫ e2) S2)) (𝟙 _) ≫
            Core.Rel.rpair (Core.Rel.graph (fun p : (A.El × B.El) × C.El => (p.1.1, p.2)) ≫ S)
              (Core.Rel.graph (fun p : (A.El × B.El) × C.El => (p.1.2, p.2)) ≫ S2)) := by
      rw [pairRelCataEqRelCataPair']
      exact relCataMapAlgCancel' (A := A.prod B) _ _

-- not ported: Freyd.Alg.pair_eq_relCata_pair_iff (03-applications.typ:92): ↔ conclusion over an arbitrary relator F

end Rel.Programs
