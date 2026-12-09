import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA4_4

/-! # Laws of freyd §4.4 (`AOP/A4_4.lean`), in Rel (laws: `Rel/Lang/Laws/AopA4_4.lean`)

Freyd's `R ⇨ S` is the prelude's `R ⇒ S` (`∼R ∪ S`: the Boolean allegory `Rel` is its own Heyting one). A map is
`dom(f) = 𝟙` with `f°f ⊑ 𝟙`. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA4_4 where
    theorem implInter(R : A ⟶ B, S : A ⟶ B, T : A ⟶ B) : (R ⇒ (S ∩ T)) = (R ⇒ S) ∩ (R ⇒ T) by Rel.Lang.Tm.impl_inter_den  -- Freyd.Alg.impl_inter, 00-laws.typ:67
    theorem implCurry(R : A ⟶ B, S : A ⟶ B, T : A ⟶ B) : (R ⇒ (S ⇒ T)) = ((R ∩ S) ⇒ T) by Rel.Lang.Tm.impl_curry_den  -- Freyd.Alg.impl_curry, 00-laws.typ:144
    -- `⇒`'s first argument `U` is the complement's universe; both laws hold at every `U`
    lean theorem implInter' {A B : Obj} (U : _root_.Rel B.El B.El) (R S T : _root_.Rel A.El B.El) :
        «⇒» U R (S ⊓ T) = «⇒» U R S ⊓ «⇒» U R T := sup_inf_left _ _ _
    lean theorem implCurry' {A B : Obj} (U : _root_.Rel B.El B.El) (R S T : _root_.Rel A.El B.El) :
        «⇒» U R («⇒» U S T) = «⇒» U (R ⊓ S) T := by
      simp only [«⇒».rel, sdiff_inf, sup_assoc]
    theorem mapCompDiv(f : D ⟶ A, R : A ⟶ C, S : B ⟶ C) if dom(f) = 𝟙, f°f ⊑ 𝟙 then f (R/S) = (f R)/S by Rel.Lang.Tm.map_comp_div_den  -- Freyd.Alg.map_comp_div, 00-laws.typ:109
    lean theorem mapCompDiv' {A B C D : Obj} (f : _root_.Rel D.El A.El) (R : _root_.Rel A.El C.El)
        (S : _root_.Rel B.El C.El) (hf : dom f = 𝟙 D.El) (hs : f° ≫ f ≤ 𝟙 A.El) :
        f ≫ Rel.Lang.rdivDen R S (𝟙 _) (𝟙 _) = Rel.Lang.rdivDen (f ≫ R) S (𝟙 _) (𝟙 _) := by
      have ef := Rel.Lang.entire_of_dom_eq ((domDef' f).symm.trans hf)
      have sf := Rel.Lang.fun_of_simple hs
      refine Core.Rel.ext fun d b => ⟨fun ⟨a, hfa, h⟩ => (Rel.Lang.rdivDen_one_iff _ _ d b).2 fun c hc =>
          ⟨a, hfa, (Rel.Lang.rdivDen_one_iff _ _ a b).1 h c hc⟩, fun h => ?_⟩
      obtain ⟨a, hfa⟩ := ef d
      refine ⟨a, hfa, (Rel.Lang.rdivDen_one_iff _ _ a b).2 fun c hc => ?_⟩
      obtain ⟨a', hfa', hr⟩ := (Rel.Lang.rdivDen_one_iff _ _ d b).1 h c hc
      exact (sf hfa' hfa) ▸ hr
    theorem divCompRecipMap(f : D ⟶ B, R : A ⟶ C, S : B ⟶ C) if dom(f) = 𝟙, f°f ⊑ 𝟙 then R/(f S) = (R/S) f° by Rel.Lang.Tm.div_comp_recip_map_den  -- Freyd.Alg.div_comp_recip_map, 00-laws.typ:124
    lean theorem divCompRecipMap' {A B C D : Obj} (f : _root_.Rel D.El B.El) (R : _root_.Rel A.El C.El)
        (S : _root_.Rel B.El C.El) (hf : dom f = 𝟙 D.El) (hs : f° ≫ f ≤ 𝟙 B.El) :
        Rel.Lang.rdivDen R (f ≫ S) (𝟙 _) (𝟙 _) = Rel.Lang.rdivDen R S (𝟙 _) (𝟙 _) ≫ f° := by
      have ef := Rel.Lang.entire_of_dom_eq ((domDef' f).symm.trans hf)
      have sf := Rel.Lang.fun_of_simple hs
      refine Core.Rel.ext fun a d => ⟨fun h => ?_, fun ⟨b, hdiv, hfb⟩ => ?_⟩
      · obtain ⟨b, hfb⟩ := ef d
        exact ⟨b, (Rel.Lang.rdivDen_one_iff _ _ a b).2 fun c hc =>
          (Rel.Lang.rdivDen_one_iff _ _ a d).1 h c ⟨b, hfb, hc⟩, hfb⟩
      · exact (Rel.Lang.rdivDen_one_iff _ _ a d).2 fun c ⟨b', hfb', hs'⟩ =>
          (Rel.Lang.rdivDen_one_iff _ _ a b).1 hdiv c ((sf hfb' hfb) ▸ hs')

end Rel.Programs
