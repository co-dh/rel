import Rel.Programs.Prelude
import Rel.Programs.Prelude.SourceLean
import Rel.Lang.Laws.AopA4_6

/-! # Laws of freyd §4.6 (`AOP/A4_6.lean`), in Rel (laws: `Rel/Lang/Laws/AopA4_6.lean`)

`Λ(R)` is a finite set, so a law that reads `Λ(R)` at every point carries `dom(Λ(R)) = 𝟙` (the set exists). `E(R)` is
`Λ(∋ R)`; `Λ(𝟙)` is freyd's `singletonMap`. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA4_6 where
    -- Freyd.Alg.Λ_comp_eps, 00-laws.typ:438
    theorem lamCompEps(R : A ⟶ B) if dom(Λ(R)) = 𝟙 then Λ(R) ∋ = R := calc
      Λ(R) ∋
        = := lamEps(R)
      R
    lean theorem lamCompEps' {A B : Obj} (R : _root_.Rel A.El B.El)
        (h : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) = R := preludeLean.lamEps R ((_root_.Rel.Lang.dom_pair _).symm.trans h)
    theorem lamFusion(f : D ⟶ A, R : A ⟶ B) if dom(f) = 𝟙, f°f ⊑ 𝟙 then Λ(f R) = f Λ(R) by Rel.Lang.Tm.lam_fusion_den  -- Freyd.Alg.Λ_fusion, 00-laws.typ:394 / 05-datatypes.typ:512
    lean theorem lamFusion' {A B D : Obj} (f : _root_.Rel D.El A.El) (R : _root_.Rel A.El B.El) (hf : dom f = 𝟙 D.El)
        (hs : f° ≫ f ≤ 𝟙 A.El) :
        Rel.Lang.lamDen (f ≫ R) ≫ Rel.Lang.elemsDen° = f ≫ (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) := by
      have ef := Rel.Lang.entire_of_dom_eq ((domDef' f).symm.trans hf)
      have sf := Rel.Lang.fun_of_simple hs
      have key : ∀ a c, f a c → ∀ b, (f ≫ R) a b ↔ R c b := fun a c hc b =>
        ⟨fun ⟨c', hc', hr⟩ => (sf hc' hc) ▸ hr, fun hr => ⟨c, hc, hr⟩⟩
      have e : Rel.Lang.lamDen (f ≫ R) = f ≫ Rel.Lang.lamDen R := by
        refine Core.Rel.ext fun a ys => ⟨fun h => ?_, fun ⟨c, hc, hl⟩ => ?_⟩
        · obtain ⟨c, hc⟩ := ef a
          obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ a ys).1 h
          exact ⟨c, hc, (Rel.Lang.lamDen_iff _ c ys).2 ⟨hp, fun b => (hm b).trans (key a c hc b)⟩⟩
        · obtain ⟨hp, hm⟩ := (Rel.Lang.lamDen_iff _ c ys).1 hl
          exact (Rel.Lang.lamDen_iff _ a ys).2 ⟨hp, fun b => (hm b).trans (key a c hc b).symm⟩
      rw [e, Relation.comp_assoc]
    -- Freyd.Alg.Λ_absorption, 00-laws.typ:413 / 07-optimisation.typ:711 / 05-datatypes.typ:730 (the prelude's `absorption`)
    theorem lamAbsorption(S : C ⟶ A, R : A ⟶ B) if dom(Λ(S)) = 𝟙 then Λ(S) E(R) = Λ(S R) := calc
      Λ(S) E(R)
        = := absorption(S, R)
      Λ(S R)
    lean theorem lamAbsorption' {A B C : Obj} (S : _root_.Rel A.El B.El) (R : _root_.Rel B.El C.El)
        (h : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫
            (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen°) =
          Rel.Lang.lamDen (S ≫ R) ≫ Rel.Lang.elemsDen° := preludeLean.absorption S R ((_root_.Rel.Lang.dom_pair _).symm.trans h)
    -- Freyd.Alg.existsImage_eq_Λ_bigUnion, 00-laws.typ:418 (the prelude's `Eunion`)
    theorem existsImageEqLamBigUnion(R : A ⟶ B) if dom(Λ(R)) = 𝟙 then E(R) = E(Λ(R)) E(∋) := calc
      E(R)
        = := Eunion(R)
      E(Λ(R)) E(∋)
    lean theorem existsImageEqLamBigUnion' {A B : Obj} (R : _root_.Rel A.El B.El)
        (h : dom (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°) = 𝟙 A.El) :
        Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ R) ≫ Rel.Lang.elemsDen° =
          (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ (Rel.Lang.lamDen R ≫ Rel.Lang.elemsDen°)) ≫
              Rel.Lang.elemsDen°) ≫
            (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)) ≫
              Rel.Lang.elemsDen°) := preludeLean.Eunion R ((_root_.Rel.Lang.dom_pair _).symm.trans h)
    theorem singletonMapNatural(f : A ⟶ B) if dom(f) = 𝟙, f°f ⊑ 𝟙 then f Λ(𝟙) = Λ(f) by Rel.Lang.Tm.singleton_natural_den  -- Freyd.Alg.singletonMap_natural, 00-laws.typ:395 (`Λ(𝟙) E(f)` is fused to `Λ(f)` by the elaborator)
    lean theorem singletonMapNatural' {A B : Obj} (f : _root_.Rel A.El B.El) (hf : dom f = 𝟙 A.El)
        (hs : f° ≫ f ≤ 𝟙 B.El) :
        f ≫ (Rel.Lang.lamDen (𝟙 B.El) ≫ Rel.Lang.elemsDen°) = Rel.Lang.lamDen f ≫ Rel.Lang.elemsDen° := by
      have := lamFusion' f (𝟙 B.El) hf hs; rwa [Relation.comp_eq, eq_comm] at this

-- not ported: Λ_eps_reflection (00-laws.typ:390, 08-thinning.typ:79): `Λ(∋) = 𝟙` is the prelude's `setify`, which sorts and drops repeats, so it is not `𝟙` on an array that is not a set
-- not ported: Λ_eq_singleton_existsImage (00-laws.typ:410, 07-optimisation.typ:621, 10-appendix.typ:267): `Λ(R) = Λ(𝟙) E(R)`; the elaborator fuses `Λ(𝟙) E(R)` to `Λ(R)` (`Tm.fuseLam`), so the statement is `Λ(R) = Λ(R)`, a syntactic identity

end Rel.Programs
