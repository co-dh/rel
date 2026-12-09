import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_1

/-! # Rows of freyd `AOP/A5_1.lean` (B&dM §5.1 Relators), in Rel (laws: `Rel/Lang/Laws/AopA5_1.lean`) -/

namespace Rel.Programs
open scoped Rel.Core.Rel

-- the list instance: freyd's relator parameter `F` is the list relator `F(R)`, whose relator axioms are `mapDen_id/comp/recip/mono`
open Rel.Programs.prelude in
rel_program aopA5_1 where
    -- Relator.map_is_map (05-datatypes:19) at F(R) = list relator: `Map f` is the two halves, entire and simple
    theorem mapIsMapEntire(f : A ⟶ B) if 𝟙 ⊑ f f° then 𝟙 ⊑ L(f) L(f)° by Rel.Lang.Tm.map_is_map_entire_den
    theorem mapIsMapSimple(f : A ⟶ B) if f° f ⊑ 𝟙 then L(f)° L(f) ⊑ 𝟙 by Rel.Lang.Tm.map_is_map_simple_den
    -- Relator.map_inter_le (05-datatypes:37) at the list relator
    theorem mapInterLe(R : A ⟶ B, S : A ⟶ B) : L(R ∩ S) ⊑ L(R) ∩ L(S) by Rel.Lang.Tm.map_inter_le_den
    -- Relator.map_inter_coreflexive (05-datatypes:34) at the list relator; stated for any R, S (stronger: no coreflexivity needed)
    theorem mapInterCoreflexive(R : A ⟶ B, S : A ⟶ B) : L(R ∩ S) = L(R) ∩ L(S) by Rel.Lang.Tm.map_inter_coreflexive_den
    -- Relator.map_dom (05-datatypes:39) at the list relator
    theorem mapDom(R : A ⟶ B) : L(dom(R)) = dom(L(R)) by Rel.Lang.Tm.map_dom_den
    lean theorem mapIsMapEntire' {A B : Obj} (f : _root_.Rel A.El B.El) (h : 𝟙 _ ≤ f ≫ f°) :
        𝟙 _ ≤ Rel.Lang.listRelator.map f ≫ (Rel.Lang.listRelator.map f)° := by
      have := Rel.Lang.mapDen_entire h; rwa [Rel.Lang.mapDen_eq_listRelator] at this
    lean theorem mapIsMapSimple' {A B : Obj} (f : _root_.Rel A.El B.El) (h : f° ≫ f ≤ 𝟙 _) :
        (Rel.Lang.listRelator.map f)° ≫ Rel.Lang.listRelator.map f ≤ 𝟙 _ := by
      have := Rel.Lang.mapDen_simple h; rwa [Rel.Lang.mapDen_eq_listRelator] at this
    lean theorem mapInterLe' {A B : Obj} (R S : _root_.Rel A.El B.El) :
        Rel.Lang.listRelator.map (R ⊓ S) ≤ Rel.Lang.listRelator.map R ⊓ Rel.Lang.listRelator.map S := by
      simp only [← Rel.Lang.mapDen_eq_listRelator]; exact (Rel.Lang.mapDen_inter R S).le
    lean theorem mapInterCoreflexive' {A B : Obj} (R S : _root_.Rel A.El B.El) :
        Rel.Lang.listRelator.map (R ⊓ S) = Rel.Lang.listRelator.map R ⊓ Rel.Lang.listRelator.map S := by
      simp only [← Rel.Lang.mapDen_eq_listRelator]; exact Rel.Lang.mapDen_inter R S
    lean theorem mapDom' {A B : Obj} (R : _root_.Rel A.El B.El) :
        Rel.Lang.listRelator.map (dom R) = dom (X0 := A.arr) (X1 := B.arr) (Rel.Lang.listRelator.map R) := by
      rw [domDef', domDef']; simp only [← Rel.Lang.mapDen_eq_listRelator]; exact Rel.Lang.mapDen_dom R

-- not ported: Relator.map_recip_map (05-datatypes:19): the converse of a map; at F(R) it is fmapRecip (A5_5_TypeFunctor) for every R, not only maps
-- not ported: Relator.map_recip, Relator.preservesRecip_of_tabular (05-datatypes:29, :26): at F(R) both are fmapRecip (A5_5_TypeFunctor), cited not restated
-- not ported: Relator.map_laxNatural (05-datatypes:808): needs a second relator and a family φ, elements quantified over R (laxNatural_* are not portable)

end Rel.Programs
