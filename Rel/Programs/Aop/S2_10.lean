import Rel.Programs.Prelude
import Rel.Programs.Prelude.SourceLean
import Rel.Lang.Laws.AopS2_10

/-! # Allegory laws of freyd §2.10 (`Freyd/S2_10.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. Premises `Entire R`, `Simple f` are `dom(R) = 𝟙`, `f°f ⊑ 𝟙`
(`Rel/Lang/Laws/AopS2_10.lean`). -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopS2_10 where
    theorem recipInter(R : A ⟶ B, S : A ⟶ B) : (R ∩ S)° = R° ∩ S° by Rel.Lang.Tm.recip_inter_den  -- Freyd.Alg.Allegory.recip_inter, 00-laws.typ:20
    theorem recipMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then R° ⊑ S° by Rel.Lang.Tm.recip_mono_den  -- Freyd.Alg.recip_mono, 00-laws.typ:240
    theorem domInter(R : A ⟶ B, S : A ⟶ B) : dom(R ∩ S) = 𝟙 ∩ (S R°) by Rel.Lang.Tm.dom_inter_den  -- Freyd.Alg.dom_inter, 00-laws.typ:267
    theorem domCompLe(R : A ⟶ B, S : B ⟶ C) : dom(R S) ⊑ dom(R) := calc  -- Freyd.Alg.dom_comp_le, 00-laws.typ:265
      dom(R S)
        ⊑ := domComp(R, S)
      dom(R)
    -- Freyd.Alg.entire_comp, 00-laws.typ:275
    theorem entireComp(R : A ⟶ B, S : B ⟶ C) if hR : dom(R) = 𝟙, hS : dom(S) = 𝟙 then dom(R S) = 𝟙 := calc
      dom(R S)
        = := domCompDom(R, S)
      dom(R dom(S))
        = := hS
      dom(R 𝟙)
        = := idComm(R)
      dom(R)
        = := hR
      𝟙
    -- Freyd.Alg.entire_of_comp_entire, 00-laws.typ:280
    theorem entireOfCompEntire(R : A ⟶ B, S : B ⟶ C) if h : dom(R S) = 𝟙 then dom(R) = 𝟙 := calc
      dom(R)
        = := meetOfLe(dom(R), 𝟙)
      dom(R) ∩ 𝟙
        = := h
      dom(R) ∩ dom(R S)
        = := meetComm(dom(R), dom(R S))
      dom(R S) ∩ dom(R)
        = := meetOfLe(dom(R S), dom(R))
      dom(R S)
        = := h
      𝟙
    -- Freyd.Alg.simple_comp, 00-laws.typ:276
    theorem simpleComp(f : A ⟶ B, g : B ⟶ C) if hf : f°f ⊑ 𝟙, hg : g°g ⊑ 𝟙 then (f g)°(f g) ⊑ 𝟙 := calc
      (f g)°(f g)
        = := idComm(g° f° f g)
      g° f° f g
        ⊑ := hf
      g° 𝟙 g
        = := idComm(g° g)
      g° g
        ⊑ := hg
      𝟙
    -- only the entire half of `Map f` is used, so the premise is `dom(f) = 𝟙`
    -- Freyd.Alg.map_entire_le, 00-laws.typ:75
    theorem mapEntireLe(f : A ⟶ B) if h : dom(f) = 𝟙 then 𝟙 ⊑ f f° := calc
      𝟙
        = := h
      dom(f)
        ⊑ := domLeRecip(f)
      f f°
    theorem eqOfLeEntireSimple(X : A ⟶ B, Y : A ⟶ B) if dom(X) = 𝟙, Y°Y ⊑ 𝟙, X ⊑ Y then X = Y by Rel.Lang.Tm.eq_of_le_entire_simple_den  -- Freyd.Alg.eq_of_le_entire_simple, 07-optimisation.typ:679

    lean theorem recipInter' {α β : Type} (R S : _root_.Rel α β) : (R ⊓ S)° = R° ⊓ S° := Core.Rel.ext fun _ _ => Iff.rfl
    lean theorem recipMono' {α β : Type} (R S : _root_.Rel α β) (h : R ≤ S) : R° ≤ S° := Core.Rel.recip_mono h
    lean theorem domInter' {A B : Obj} (R S : _root_.Rel A.El B.El) : dom (R ⊓ S) = 𝟙 A.El ⊓ (S ≫ R°) := by
      rw [domDef']
      exact Core.Rel.ext fun a a' => and_congr_right fun e => by
        subst e
        exact ⟨fun ⟨b, ⟨_, hs⟩, hr, _⟩ => ⟨b, hs, hr⟩, fun ⟨b, hs, hr⟩ => ⟨b, ⟨hr, hs⟩, hr, hs⟩⟩
    lean theorem domCompLe' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El) : dom (R ≫ S) ≤ dom R :=
      (_root_.Rel.Lang.dom_pair _).le.trans ((preludeLean.domComp R S).trans (_root_.Rel.Lang.dom_pair R).ge)
    lean theorem entireComp' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El) (hR : dom R = 𝟙 A.El)
        (hS : dom S = 𝟙 B.El) : dom (R ≫ S) = 𝟙 A.El :=
      le_antisymm ((_root_.Rel.Lang.dom_pair _).le.trans (preludeLean.domLeId _)) fun a _ e => by
        subst e
        obtain ⟨⟨_, b⟩, ⟨_, hb⟩, _⟩ : dom R a a := by rw [hR]
        obtain ⟨⟨_, c⟩, ⟨_, hc⟩, _⟩ : dom S b b := by rw [hS]
        exact ⟨(a, c), ⟨rfl, b, hb, hc⟩, rfl⟩
    lean theorem entireOfCompEntire' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El)
        (h : dom (R ≫ S) = 𝟙 A.El) : dom R = 𝟙 A.El :=
      le_antisymm ((_root_.Rel.Lang.dom_pair R).le.trans (preludeLean.domLeId R))
        (h.ge.trans ((_root_.Rel.Lang.dom_pair _).le.trans ((preludeLean.domComp R S).trans (_root_.Rel.Lang.dom_pair R).ge)))
    lean theorem simpleComp' {α β γ : Type} (f : _root_.Rel α β) (g : _root_.Rel β γ) (hf : f° ≫ f ≤ 𝟙 β)
        (hg : g° ≫ g ≤ 𝟙 γ) : (f ≫ g)° ≫ (f ≫ g) ≤ 𝟙 γ :=
      fun _ _ ⟨a, ⟨b, hab, hbc⟩, _, hab', hb'c'⟩ => hg _ _ ⟨b, hbc, (hf _ _ ⟨a, hab, hab'⟩) ▸ hb'c'⟩
    lean theorem mapEntireLe' {A B : Obj} (f : _root_.Rel A.El B.El) (h : dom f = 𝟙 A.El) : 𝟙 A.El ≤ f ≫ f° :=
      h.ge.trans ((_root_.Rel.Lang.dom_pair f).le.trans (preludeLean.domLeRecip f))
    lean theorem eqOfLeEntireSimple' {A B : Obj} (X Y : _root_.Rel A.El B.El) (hX : dom X = 𝟙 A.El)
        (hY : Y° ≫ Y ≤ 𝟙 B.El) (h : X ≤ Y) : X = Y :=
      le_antisymm h fun a b hy => by
        obtain ⟨⟨_, b'⟩, ⟨_, hb'⟩, _⟩ : dom X a a := by rw [hX]
        exact (hY _ _ ⟨a, h _ _ hb', hy⟩) ▸ hb'

-- not ported: recipId (Freyd.Alg.recip_id): the elaborator reduces `𝟙°` to `𝟙` (`Elab.convs`), so the statement is `𝟙 = 𝟙`, a syntactic identity
-- not ported: mapComp (map_comp): `Map (f ≫ g)` concludes entire ∧ simple, and a theorem here states one relation law; it is `entire_comp` with `simple_comp`

end Rel.Programs
