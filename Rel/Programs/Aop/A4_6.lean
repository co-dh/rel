import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA4_6

/-! # Laws of freyd §4.6 (`AOP/A4_6.lean`), in Rel (laws: `Rel/Lang/Laws/AopA4_6.lean`)

`Λ(R)` is a finite set, so a law that reads `Λ(R)` at every point carries `dom(Λ(R)) = 𝟙` (the set exists). `E(R)` is
`Λ(∋ R)`; `Λ(𝟙)` is freyd's `singletonMap`. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA4_6 where
    -- Freyd.Alg.Λ_comp_eps, 00-laws.typ:438
    lean theorem lamCompEps' {A B : Obj} (R0 : _root_.Rel A.El B.El) (h1 : Eq (α := _root_.Rel A.El A.El) (Eq ⊓ Relation.Comp (β := List B.El) (@Lang.lamDen A B R0) (Relation.Comp (β := { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (@Lang.elemsDen B)° (Relation.Comp (β := List B.El) (@Lang.elemsDen B) (@Lang.lamDen A B R0)°))) Eq) : Relation.Comp (β := List B.El) (@Lang.lamDen A B R0) (Relation.Comp (β := { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (@Lang.elemsDen B)° (Relation.Comp (β := List B.El) (@Lang.elemsDen B) (@Lang.memDen B))) = R0 := calc
        (Relation.Comp (β := B.arr.El) (@Lang.lamDen A B R0) (Relation.Comp (β := B.set.El) (@Lang.elemsDen B)° (Relation.Comp (β := B.arr.El) (@Lang.elemsDen B) (@Lang.memDen B))) : _root_.Rel A.El B.El)
        _ = (R0 : _root_.Rel A.El B.El) := by rel_step [] (lamEps.rel (A := A) (B := B) R0 (by rel_step [] h1))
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
    lean theorem lamAbsorption' {C A B : Obj} (R0 : _root_.Rel C.El A.El) (R1 : _root_.Rel A.El B.El) (h1 : Eq (α := _root_.Rel C.El C.El) (Eq ⊓ Relation.Comp (β := List A.El) (@Lang.lamDen C A R0) (Relation.Comp (β := { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l }) (@Lang.elemsDen A)° (Relation.Comp (β := List A.El) (@Lang.elemsDen A) (@Lang.lamDen C A R0)°))) Eq) : Eq (α := _root_.Rel C.El { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (Relation.Comp (β := List A.El) (@Lang.lamDen C A R0) (Relation.Comp (β := { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l }) (@Lang.elemsDen A)° (Relation.Comp (β := List B.El) (@Lang.lamDen A.set B (Relation.Comp (β := List A.El) (@Lang.elemsDen A) (@Lang.memDen A ≫ R1))) (@Lang.elemsDen B)°))) (Relation.Comp (β := List B.El) (@Lang.lamDen C B (R0 ≫ R1)) (@Lang.elemsDen B)°) := calc
        (Relation.Comp (β := A.arr.El) (@Lang.lamDen C A R0) (Relation.Comp (β := A.set.El) (@Lang.elemsDen A)° (Relation.Comp (β := B.arr.El) (@Lang.lamDen A.set B (Relation.Comp (β := A.arr.El) (@Lang.elemsDen A) (@Lang.memDen A ≫ R1))) (@Lang.elemsDen B)°)) : _root_.Rel C.El { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l })
        _ = (Relation.Comp (β := B.arr.El) (@Lang.lamDen C B (R0 ≫ R1)) (@Lang.elemsDen B)° : _root_.Rel C.El { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) := by rel_step [] (absorption.rel (A := C) (B := A) (C := B) R0 R1 (by rel_step [] h1))
    -- Freyd.Alg.existsImage_eq_Λ_bigUnion, 00-laws.typ:418 (the prelude's `Eunion`)
    lean theorem existsImageEqLamBigUnion' {A B : Obj} (R0 : _root_.Rel A.El B.El) (h1 : Eq (α := _root_.Rel A.El A.El) (Eq ⊓ Relation.Comp (β := List B.El) (@Lang.lamDen A B R0) (Relation.Comp (β := { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (@Lang.elemsDen B)° (Relation.Comp (β := List B.El) (@Lang.elemsDen B) (@Lang.lamDen A B R0)°))) Eq) : Eq (α := _root_.Rel { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l } { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (Relation.Comp (β := List B.El) (@Lang.lamDen A.set B (Relation.Comp (β := List A.El) (@Lang.elemsDen A) (@Lang.memDen A ≫ R0))) (@Lang.elemsDen B)°) (Relation.Comp (β := List { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (@Lang.lamDen A.set B.set (Relation.Comp (β := List A.El) (@Lang.elemsDen A) (Relation.Comp (β := A.El) (@Lang.memDen A) (Relation.Comp (β := List B.El) (@Lang.lamDen A B R0) (@Lang.elemsDen B)°)))) (Relation.Comp (β := { l : List { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l } // List.Pairwise (ordVia B.set.ElK { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) l }) (@Lang.elemsDen B.set)° (@union.rel B))) := calc
        (Relation.Comp (β := B.arr.El) (@Lang.lamDen A.set B (Relation.Comp (β := A.arr.El) (@Lang.elemsDen A) (@Lang.memDen A ≫ R0))) (@Lang.elemsDen B)° : _root_.Rel { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l } { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l })
        _ = (Relation.Comp (β := B.set.arr.El) (@Lang.lamDen A.set B.set (Relation.Comp (β := A.arr.El) (@Lang.elemsDen A) (Relation.Comp (β := A.El) (@Lang.memDen A) (Relation.Comp (β := B.arr.El) (@Lang.lamDen A B R0) (@Lang.elemsDen B)°)))) (Relation.Comp (β := B.set.set.El) (@Lang.elemsDen B.set)° (@union.rel B)) : _root_.Rel { l : List A.El // List.Pairwise (ordVia A.ElK A.El) l } { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) := by rel_step [union] (Eunion.rel (A := A) (B := B) R0 (by rel_step [] h1))
    theorem singletonMapNatural(f : A ⟶ B) if dom(f) = 𝟙, f°f ⊑ 𝟙 then f Λ(𝟙) = Λ(f) by Rel.Lang.Tm.singleton_natural_den  -- Freyd.Alg.singletonMap_natural, 00-laws.typ:395 (`Λ(𝟙) E(f)` is fused to `Λ(f)` by the elaborator)
    lean theorem singletonMapNatural' {A B : Obj} (f : _root_.Rel A.El B.El) (hf : dom f = 𝟙 A.El)
        (hs : f° ≫ f ≤ 𝟙 B.El) :
        f ≫ (Rel.Lang.lamDen (𝟙 B.El) ≫ Rel.Lang.elemsDen°) = Rel.Lang.lamDen f ≫ Rel.Lang.elemsDen° := by
      have := lamFusion' f (𝟙 B.El) hf hs; rwa [Relation.comp_eq, eq_comm] at this

-- not ported: Λ_eps_reflection (00-laws.typ:390, 08-thinning.typ:79): `Λ(∋) = 𝟙` is the prelude's `setify`, which sorts and drops repeats, so it is not `𝟙` on an array that is not a set
-- not ported: Λ_eq_singleton_existsImage (00-laws.typ:410, 07-optimisation.typ:621, 10-appendix.typ:267): `Λ(R) = Λ(𝟙) E(R)`; the elaborator fuses `Λ(𝟙) E(R)` to `Λ(R)` (`Tm.fuseLam`), so the statement is `Λ(R) = Λ(R)`, a syntactic identity

end Rel.Programs
