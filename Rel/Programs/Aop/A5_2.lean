import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_2

/-! # Product laws of freyd `AOP/A5_2.lean` (chapter 05-datatypes), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position beside it. `⟨R,S⟩` is `RelProd.pair`, `π₁`/`π₂` its projections, `⟨π₁R,π₂S⟩` is `prodMap` (`R × S` elaborates with a domain guard, so it is not used)
(`Rel/Lang/Laws/AopA5_2.lean`). -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA5_2 where
    theorem pairOutl(R : A ⟶ B, S : A ⟶ C) : ⟨R,S⟩π₁ = dom(S) R by Rel.Lang.Tm.pair_outl_den  -- Freyd.Alg.RelProd.pair_outl, 05-datatypes.typ:56
    theorem pairOutr(R : A ⟶ B, S : A ⟶ C) : ⟨R,S⟩π₂ = dom(R) S by Rel.Lang.Tm.pair_outr_den  -- Freyd.Alg.RelProd.pair_outr, 05-datatypes.typ:58
    lean theorem pairOutl' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel A.El C.El) :
        Core.Rel.rpair R S ≫ Core.Rel.graph Prod.fst = dom S ≫ R := by
      rw [domDef' S]
      exact Core.Rel.ext fun a b => ⟨fun ⟨p, ⟨h, hs⟩, e⟩ => ⟨a, ⟨rfl, p.2, hs, hs⟩, e ▸ h⟩,
        fun ⟨_, ⟨e, c, hc, _⟩, h⟩ => ⟨(b, c), ⟨e ▸ h, hc⟩, rfl⟩⟩
    lean theorem pairOutr' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel A.El C.El) :
        Core.Rel.rpair R S ≫ Core.Rel.graph Prod.snd = dom R ≫ S := by
      rw [domDef' R]
      exact Core.Rel.ext fun a b => ⟨fun ⟨p, ⟨hr, h⟩, e⟩ => ⟨a, ⟨rfl, p.1, hr, hr⟩, e ▸ h⟩,
        fun ⟨_, ⟨e, c, hc, _⟩, h⟩ => ⟨(c, b), ⟨hc, e ▸ h⟩, rfl⟩⟩
    lean theorem pairOutlLe' {α β γ : Type} (R : _root_.Rel α β) (S : _root_.Rel α γ) :
        Core.Rel.rpair R S ≫ Core.Rel.graph Prod.fst ≤ R := fun _ _ ⟨_, ⟨h, _⟩, e⟩ => e ▸ h
    lean theorem pairOutrLe' {α β γ : Type} (R : _root_.Rel α β) (S : _root_.Rel α γ) :
        Core.Rel.rpair R S ≫ Core.Rel.graph Prod.snd ≤ S := fun _ _ ⟨_, ⟨_, h⟩, e⟩ => e ▸ h
    -- Freyd.Alg.RelProd.pair_outl_le, 05-datatypes.typ:63
    theorem pairOutlLe(R : A ⟶ B, S : A ⟶ C) : ⟨R,S⟩π₁ ⊑ R := calc
      ⟨R,S⟩π₁
        = := pairOutl(R, S)
      dom(S) R
        ⊑ := domLeId(S)
      𝟙 R
        = := idComm(R)
      R
    -- Freyd.Alg.RelProd.pair_outr_le, 05-datatypes.typ:63
    theorem pairOutrLe(R : A ⟶ B, S : A ⟶ C) : ⟨R,S⟩π₂ ⊑ S := calc
      ⟨R,S⟩π₂
        = := pairOutr(R, S)
      dom(R) S
        ⊑ := domLeId(R)
      𝟙 S
        = := idComm(S)
      S
    theorem pairProdMap(X : A ⟶ B, Y : A ⟶ C, R : B ⟶ D, S : C ⟶ E) : ⟨X,Y⟩⟨π₁R,π₂S⟩ = ⟨X R, Y S⟩ by Rel.Lang.Tm.pair_prodMap_den  -- Freyd.Alg.RelProd.pair_prodMap, 05-datatypes.typ:100
    theorem pairRecipPair(X : A ⟶ B, Y : A ⟶ C, R : D ⟶ B, S : D ⟶ C) : ⟨X,Y⟩⟨R,S⟩° = (X R°) ∩ (Y S°) by Rel.Lang.Tm.pair_recip_pair_den  -- Freyd.Alg.RelProd.pair_recip_pair, 05-datatypes.typ:116
    theorem recipPairPairLe(R : A ⟶ B, S : A ⟶ C, U : A ⟶ D, V : A ⟶ E) : ⟨R,S⟩°⟨U,V⟩ ⊑ ⟨π₁|(R° U),π₂|(S° V)⟩ by Rel.Lang.Tm.recip_pair_pair_le_den  -- Freyd.Alg.RelProd.recip_pair_pair_le, 05-datatypes.typ:120
    theorem compPairLe(X : A ⟶ B, R : B ⟶ C, S : B ⟶ D) : X ⟨R,S⟩ ⊑ ⟨X R, X S⟩ by Rel.Lang.Tm.comp_pair_le_den  -- Freyd.Alg.RelProd.comp_pair_le, 05-datatypes.typ:129
    lean theorem pairProdMap' {α β γ δ ε : Type} (X : _root_.Rel α β) (Y : _root_.Rel α γ) (R : _root_.Rel β δ)
        (S : _root_.Rel γ ε) :
        Core.Rel.rpair X Y ≫ Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ S) =
          Core.Rel.rpair (X ≫ R) (Y ≫ S) :=
      Core.Rel.ext fun _ _ => ⟨fun ⟨p, ⟨hx, hy⟩, ⟨_, ex, hr⟩, ⟨_, ey, hs⟩⟩ => ⟨⟨p.1, hx, ex ▸ hr⟩, ⟨p.2, hy, ey ▸ hs⟩⟩,
        fun ⟨⟨b, hx, hr⟩, ⟨c, hy, hs⟩⟩ => ⟨(b, c), ⟨hx, hy⟩, ⟨b, rfl, hr⟩, ⟨c, rfl, hs⟩⟩⟩
    lean theorem pairRecipPair' {α β γ δ : Type} (X : _root_.Rel α β) (Y : _root_.Rel α γ) (R : _root_.Rel δ β)
        (S : _root_.Rel δ γ) : Core.Rel.rpair X Y ≫ (Core.Rel.rpair R S)° = (X ≫ R°) ⊓ (Y ≫ S°) :=
      Core.Rel.ext fun _ _ => ⟨fun ⟨p, ⟨hx, hy⟩, hr, hs⟩ => ⟨⟨p.1, hx, hr⟩, ⟨p.2, hy, hs⟩⟩,
        fun ⟨⟨b, hx, hr⟩, ⟨c, hy, hs⟩⟩ => ⟨(b, c), ⟨hx, hy⟩, hr, hs⟩⟩
    lean theorem recipPairPairLe' {α β γ δ ε : Type} (R : _root_.Rel α β) (S : _root_.Rel α γ) (U : _root_.Rel α δ)
        (V : _root_.Rel α ε) :
        (Core.Rel.rpair R S)° ≫ Core.Rel.rpair U V ≤
          Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ (R° ≫ U)) (Core.Rel.graph Prod.snd ≫ (S° ≫ V)) :=
      fun _ _ ⟨c, ⟨hr, hs⟩, hu, hv⟩ => ⟨⟨_, rfl, c, hr, hu⟩, ⟨_, rfl, c, hs, hv⟩⟩
    lean theorem compPairLe' {α β γ δ : Type} (X : _root_.Rel α β) (R : _root_.Rel β γ) (S : _root_.Rel β δ) :
        X ≫ Core.Rel.rpair R S ≤ Core.Rel.rpair (X ≫ R) (X ≫ S) :=
      fun _ _ ⟨c, hx, hr, hs⟩ => ⟨⟨c, hx, hr⟩, ⟨c, hx, hs⟩⟩
    -- only the simple half of `Map f` is used, so the premise is `f°f ⊑ 𝟙`
    theorem mapCompPair(f : A ⟶ B, R : B ⟶ C, S : B ⟶ D) if f°f ⊑ 𝟙 then f ⟨R,S⟩ = ⟨f R, f S⟩ by Rel.Lang.Tm.map_comp_pair_den  -- Freyd.Alg.RelProd.map_comp_pair, 05-datatypes.typ:124
    lean theorem mapCompPair' {α β γ δ : Type} (f : _root_.Rel α β) (R : _root_.Rel β γ) (S : _root_.Rel β δ)
        (hf : f° ≫ f ≤ 𝟙 β) : f ≫ Core.Rel.rpair R S = Core.Rel.rpair (f ≫ R) (f ≫ S) :=
      Core.Rel.ext fun _ _ => ⟨fun ⟨c, hx, hr, hs⟩ => ⟨⟨c, hx, hr⟩, ⟨c, hx, hs⟩⟩,
        fun ⟨⟨c, hx, hr⟩, ⟨_, hx', hs⟩⟩ => ⟨c, hx, hr, Rel.Lang.fun_of_simple hf hx' hx ▸ hs⟩⟩
    -- Freyd.Alg.prodMap_outl_le, 05-datatypes.typ:87
    theorem prodMapOutlLe(R : A ⟶ C, S : B ⟶ D) : ⟨π₁R,π₂S⟩π₁ ⊑ π₁ R := calc
      ⟨π₁R,π₂S⟩π₁
        ⊑ := pairOutlLe(π₁R, π₂S)
      π₁ R
    lean theorem prodMapOutlLe' {α β γ δ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β δ) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ S) ≫ Core.Rel.graph Prod.fst ≤
          Core.Rel.graph Prod.fst ≫ R := pairOutlLe' _ _
    -- Freyd.Alg.prodMap_outr_le, 05-datatypes.typ:87
    theorem prodMapOutrLe(R : A ⟶ C, S : B ⟶ D) : ⟨π₁R,π₂S⟩π₂ ⊑ π₂ S := calc
      ⟨π₁R,π₂S⟩π₂
        ⊑ := pairOutrLe(π₁R, π₂S)
      π₂ S
    lean theorem prodMapOutrLe' {α β γ δ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β δ) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ S) ≫ Core.Rel.graph Prod.snd ≤
          Core.Rel.graph Prod.snd ≫ S := pairOutrLe' _ _

-- not ported: prodMap_out_le (Freyd.Alg.prodMap_out_le): a conjunction, ported as prodMapOutlLe and prodMapOutrLe
-- not ported: unzip_lax (Freyd.Alg.unzip_lax): states a law of an arbitrary relator `F` over `unzip F`; rel has no relator variable, only functors `F(R)` of a fixed shape

end Rel.Programs
