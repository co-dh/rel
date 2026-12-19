module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §5.1 (`AOP/A5_1.lean`, B&dM §5.1 Relators) at the list relator `L`, as Lean declarations

freyd states each row over a relator parameter; here it is `L = Lang.listRelator.map`, whose fields are the relator axioms.
`map_inter_coreflexive` (05-datatypes:34) holds for any two relations and is the law `mapInter` (Laws/Prog);
`map_inter_le` (:37) is its `≤` half, so neither is restated. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Relator.map_is_map (05-datatypes:19), entire half: `L` carries `𝟙 ⊑ f f°` through `map_mono`. -/
theorem mapIsMapEntire {f : A ⟶ B} (h : 𝟙 ≤ f ≫ f°) : 𝟙 ≤ L f ≫ (L f)° :=
  calc 𝟙 ≤ L 𝟙 := by rel_step [L] (ge_of_eq (Core.listRelator.map_id A.El))
    _ ≤ L (f ≫ f°) := by rel_step [L] (Core.listRelator.map_mono h)
    _ = L f ≫ L f° := by rel_step [L] (Core.listRelator.map_comp f f°)
    _ = L f ≫ (L f)° := by rel_step [L] (Core.listRelator.map_recip f)

/-- Relator.map_is_map (05-datatypes:19), simple half: `L` carries `f° f ⊑ 𝟙` through `map_mono`. -/
theorem mapIsMapSimple {f : A ⟶ B} (h : f° ≫ f ≤ 𝟙) : (L f)° ≫ L f ≤ 𝟙 :=
  calc (L f)° ≫ L f = L f° ≫ L f := by rel_step [L] (Core.listRelator.map_recip f)
    _ = L (f° ≫ f) := by rel_step [L] (Core.listRelator.map_comp f° f)
    _ ≤ L 𝟙 := by rel_step [L] (Core.listRelator.map_mono h)
    _ = 𝟙 := by rel_step [L] (Core.listRelator.map_id B.El)

/-- Relator.map_dom (05-datatypes:39): `L(dom R) = dom(L R)`, by `mapInter` and the relator axioms. -/
theorem mapDom (R : A ⟶ B) : L (dom R) = dom (L R) :=
  calc L (dom R) = L 𝟙 ⊓ L (R ≫ R°) := by rel_step [dom] (mapInter 𝟙 (R ≫ R°))
    _ = 𝟙 ⊓ L (R ≫ R°) := by rel_step [L] (Core.listRelator.map_id A.El)
    _ = 𝟙 ⊓ L R ≫ L R° := by rel_step [L] (Core.listRelator.map_comp R R°)
    _ = dom (L R) := by rel_step [dom, L] (Core.listRelator.map_recip R)

end Rel.Programs.Aop