import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA4_2

/-! # Laws of freyd §4.2 (`AOP/A4_2.lean`), in Rel (laws: `Rel/Lang/Laws/AopA4_2.lean`) -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA4_2 where
    -- `S = R° ∧ Map R` is three theorems: `S = R°`, `dom(R) = 𝟙`, `R°R ⊑ 𝟙`
    theorem recipOfCompId(R : A ⟶ B, S : B ⟶ A) if 𝟙 ⊑ R S, S R ⊑ 𝟙 then S = R° by Rel.Lang.Tm.recip_of_comp_id_den  -- Freyd.Alg.recip_of_comp_id, 04-relations.typ:16
    lean theorem recipOfCompId' {α β : Type} (R : _root_.Rel α β) (S : _root_.Rel β α) (h1 : 𝟙 α ≤ R ≫ S)
        (h2 : S ≫ R ≤ 𝟙 β) : S = R° :=
      Core.Rel.ext fun b a => ⟨fun hs => let ⟨_, hr, _⟩ := h1 a a rfl; h2 b _ ⟨a, hs, hr⟩ ▸ hr,
        fun hr => let ⟨_, _, hs'⟩ := h1 a a rfl; (h2 _ b ⟨a, hs', hr⟩) ▸ hs'⟩
    -- Freyd.Alg.recip_of_comp_id (Map R, entire), 04-relations.typ:16
    theorem entireOfCompId(R : A ⟶ B, S : B ⟶ A) if 𝟙 ⊑ R S then dom(R) = 𝟙 := calc
      dom(R)
        = := meetOfLe(dom(R), 𝟙)
      dom(R) ∩ 𝟙
        = := entireOfIdLe(R S)
      dom(R) ∩ dom(R S)
        = := meetComm(dom(R), dom(R S))
      dom(R S) ∩ dom(R)
        = := meetOfLe(dom(R S), dom(R))
      dom(R S)
        = := entireOfIdLe(R S)
      𝟙
    lean theorem entireOfCompId' {A B : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El A.El)
        (h : 𝟙 A.El ≤ R ≫ S) : dom R = 𝟙 A.El := by
      rw [domDef' R]
      exact Core.Rel.ext fun a b => ⟨fun ⟨e, _⟩ => e, fun e => by subst e; exact ⟨rfl, let ⟨c, hr, _⟩ := h a a rfl; ⟨c, hr, hr⟩⟩⟩
    -- Freyd.Alg.recip_of_comp_id (Map R, simple), 04-relations.typ:16: `recipOfCompId`, then the second premise
    theorem simpleOfCompId(R : A ⟶ B, S : B ⟶ A) if 𝟙 ⊑ R S, h : S R ⊑ 𝟙 then R°R ⊑ 𝟙 := calc
      R° R
        = := recipOfCompId(R, S)
      S R
        ⊑ := h
      𝟙
    lean theorem simpleOfCompId' {α β : Type} (R : _root_.Rel α β) (S : _root_.Rel β α) (h1 : 𝟙 α ≤ R ≫ S)
        (h : S ≫ R ≤ 𝟙 β) : R° ≫ R ≤ 𝟙 β := recipOfCompId' R S h1 h ▸ h
    theorem simpleDistInterRecip(g : C ⟶ B, X : A ⟶ B, Y : A ⟶ B) if g°g ⊑ 𝟙 then (X ∩ Y) g° = (X g°) ∩ (Y g°) by Rel.Lang.Tm.simple_dist_inter_recip_den  -- Freyd.Alg.simple_dist_inter_recip, 00-laws.typ:79
    lean theorem simpleDistInterRecip' {α β γ : Type} (g : _root_.Rel γ β) (X Y : _root_.Rel α β)
        (hg : g° ≫ g ≤ 𝟙 β) : (X ⊓ Y) ≫ g° = (X ≫ g°) ⊓ (Y ≫ g°) :=
      Core.Rel.ext fun _ _ => ⟨fun ⟨b, ⟨hx, hy⟩, hc⟩ => ⟨⟨b, hx, hc⟩, ⟨b, hy, hc⟩⟩,
        fun ⟨⟨b, hx, hc⟩, ⟨_, hy, hc'⟩⟩ => ⟨b, ⟨hx, Rel.Lang.fun_of_simple hg hc' hc ▸ hy⟩, hc⟩⟩

end Rel.Programs
