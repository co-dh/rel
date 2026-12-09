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
    -- Freyd.Alg.relCata_mapAlg_cancel, 05-datatypes.typ:471 (stated at the list functor 1+X×E)
    theorem relCataMapAlgCancel(e : 1 ⟶ A, S : A×C ⟶ A) : [nil, snoc] ⦇e,S⦈ = [e, (⦇e,S⦈ × 𝟙) S] by Rel.Lang.Tm.relCata_mapAlg_cancel_den
    -- Freyd.Alg.relCata_pair_beta, 03-applications.typ:63
    theorem relCataPairBeta(R : A ⟶ B, S : A ⟶ C) if dom(S) = 𝟙 then ⟨R,S⟩ π₁ = R by Rel.Lang.Tm.relCata_pair_beta_den
    lean theorem relCataPairBeta' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel A.El C.El)
        (h : dom S = 𝟙 A.El) : Core.Rel.rpair R S ≫ Core.Rel.graph Prod.fst = R :=
      Core.Rel.ext fun a b => ⟨fun ⟨_, ⟨hr, _⟩, e⟩ => e ▸ hr, fun hr =>
        let ⟨c, hc⟩ := Rel.Lang.entire_of_dom_eq ((domDef' S).symm.trans h) a; ⟨(b, c), ⟨hr, hc⟩, rfl⟩⟩
    -- Freyd.Alg.pair_relCata_hom, 03-applications.typ:43 (stated at the list functor 1+X×E)
    theorem pairRelCataHom(e : 1 ⟶ A, S : A×C ⟶ A, e2 : 1 ⟶ B, S2 : B×C ⟶ B) : [nil, snoc] ⟨⦇e,S⦈,⦇e2,S2⦈⟩ = [⟨e,e2⟩, (⟨⦇e,S⦈,⦇e2,S2⦈⟩ × 𝟙) ⟨⟨π₁π₁,π₂⟩S, ⟨π₁π₂,π₂⟩S2⟩] by Rel.Lang.Tm.pair_relCata_hom_den

-- not ported: Freyd.Alg.pair_eq_relCata_pair_iff (03-applications.typ:92): ↔ conclusion over an arbitrary relator F

end Rel.Programs
