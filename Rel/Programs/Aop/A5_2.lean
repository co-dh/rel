import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_2

/-! # Product laws of freyd `AOP/A5_2.lean` (chapter 05-datatypes), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position beside it. `⟨R,S⟩` is `RelProd.pair`, `π₁`/`π₂` its projections, `⟨π₁R,π₂S⟩` is `prodMap` (`R × S` elaborates with a domain guard, so it is not used)
(`Rel/Lang/Laws/AopA5_2.lean`). -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program aopA5_2 where
    theorem pairOutl(R : A ⟶ B, S : A ⟶ C) : ⟨R,S⟩π₁ = dom(S) R by Rel.Lang.Tm.pair_outl_den  -- Freyd.Alg.RelProd.pair_outl, 05-datatypes.typ:56
    theorem pairOutr(R : A ⟶ B, S : A ⟶ C) : ⟨R,S⟩π₂ = dom(R) S by Rel.Lang.Tm.pair_outr_den  -- Freyd.Alg.RelProd.pair_outr, 05-datatypes.typ:58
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
    -- only the simple half of `Map f` is used, so the premise is `f°f ⊑ 𝟙`
    theorem mapCompPair(f : A ⟶ B, R : B ⟶ C, S : B ⟶ D) if f°f ⊑ 𝟙 then f ⟨R,S⟩ = ⟨f R, f S⟩ by Rel.Lang.Tm.map_comp_pair_den  -- Freyd.Alg.RelProd.map_comp_pair, 05-datatypes.typ:124
    -- Freyd.Alg.prodMap_outl_le, 05-datatypes.typ:87
    theorem prodMapOutlLe(R : A ⟶ C, S : B ⟶ D) : ⟨π₁R,π₂S⟩π₁ ⊑ π₁ R := calc
      ⟨π₁R,π₂S⟩π₁
        ⊑ := pairOutlLe(π₁R, π₂S)
      π₁ R
    -- Freyd.Alg.prodMap_outr_le, 05-datatypes.typ:87
    theorem prodMapOutrLe(R : A ⟶ C, S : B ⟶ D) : ⟨π₁R,π₂S⟩π₂ ⊑ π₂ S := calc
      ⟨π₁R,π₂S⟩π₂
        ⊑ := pairOutrLe(π₁R, π₂S)
      π₂ S

-- not ported: prodMap_out_le (Freyd.Alg.prodMap_out_le): a conjunction, ported as prodMapOutlLe and prodMapOutrLe
-- not ported: unzip_lax (Freyd.Alg.unzip_lax): states a law of an arbitrary relator `F` over `unzip F`; rel has no relator variable, only functors `F(R)` of a fixed shape

end Rel.Programs
