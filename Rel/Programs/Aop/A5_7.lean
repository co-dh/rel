import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_7

/-! # Lax squares of freyd §5.7 (`AOP/A5_7.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it (`Rel/Lang/Laws/AopA5_7.lean`). -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA5_7 where
    theorem compSlides(Ta : A ⟶ A', Tb : B ⟶ B', Tc : C ⟶ C', X : A' ⟶ B', X' : A ⟶ B, Y : B' ⟶ C', Y' : B ⟶ C) if Ta X ⊑ X' Tb, Tb Y ⊑ Y' Tc then Ta (X Y) ⊑ (X' Y') Tc by Rel.Lang.Tm.comp_slides_den  -- Freyd.Alg.comp_slides, 05-datatypes.typ:844
    lean theorem compSlides' {α α' β β' γ γ' : Type} (Ta : _root_.Rel α α') (Tb : _root_.Rel β β')
        (Tc : _root_.Rel γ γ') (X : _root_.Rel α' β') (X' : _root_.Rel α β) (Y : _root_.Rel β' γ')
        (Y' : _root_.Rel β γ) (hX : Ta ≫ X ≤ X' ≫ Tb) (hY : Tb ≫ Y ≤ Y' ≫ Tc) : Ta ≫ (X ≫ Y) ≤ (X' ≫ Y') ≫ Tc :=
      fun a _ ⟨_, hb, e, hx, hy⟩ =>
        let ⟨b', hx', hb'⟩ := hX a e ⟨_, hb, hx⟩
        let ⟨c', hy', hc'⟩ := hY b' _ ⟨e, hb', hy⟩
        ⟨c', ⟨b', hx', hy'⟩, hc'⟩
    theorem unionSlides(Ta : A ⟶ A', Tb : B ⟶ B', X : A' ⟶ B', Y : A' ⟶ B', X' : A ⟶ B, Y' : A ⟶ B) if Ta X ⊑ X' Tb, Ta Y ⊑ Y' Tb then Ta (X ∪ Y) ⊑ (X' ∪ Y') Tb by Rel.Lang.Tm.union_slides_den  -- Freyd.Alg.union_slides, 05-datatypes.typ:804
    lean theorem unionSlides' {α α' β β' : Type} (Ta : _root_.Rel α α') (Tb : _root_.Rel β β')
        (X Y : _root_.Rel α' β') (X' Y' : _root_.Rel α β) (hX : Ta ≫ X ≤ X' ≫ Tb) (hY : Ta ≫ Y ≤ Y' ≫ Tb) :
        Ta ≫ (X ⊔ Y) ≤ (X' ⊔ Y') ≫ Tb := fun a c ⟨b, hb, h⟩ => h.elim
      (fun hx => let ⟨b', h', hb'⟩ := hX a c ⟨b, hb, hx⟩; ⟨b', Or.inl h', hb'⟩)
      (fun hy => let ⟨b', h', hb'⟩ := hY a c ⟨b, hb, hy⟩; ⟨b', Or.inr h', hb'⟩)
    -- not ported: Freyd.Alg.laxNatural_comp_slide (05-datatypes.typ:778): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_hcomp_outer_first (05-datatypes.typ:784): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_union (05-datatypes.typ:800): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_hcomp_outer_first_slide (05-datatypes.typ:797): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_union_slide (05-datatypes.typ:805): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_prod (05-datatypes.typ:814): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_prod_slide (05-datatypes.typ:821): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_sum (05-datatypes.typ:824): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_sum_slide (05-datatypes.typ:829): laxNatural_* quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.recip_oplax (05-datatypes.typ:900): oplax naturality quantifies over every relation R and a relator F
    -- not ported: Freyd.Alg.laxNatural_const_iff (05-datatypes.typ:915): laxNatural_* quantifies over every relation R and a relator F

end Rel.Programs
