import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd `AOP/A5_7_ListBeads.lean` (B&dM §5.7), at the list relator `L`, as Lean declarations

Not ported:
- prefixLax (the row `prefix : L ⇝ L`): the same statement as `prefixLaxNatural`.
- prefix_not_strict (07-optimisation.typ:513): a negative existential, not an equation or inclusion of relations. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.RelSet.ListRel.prefix_lax_natural (07-optimisation.typ:512): `prefix = cat° π₁` is lax natural for `L`,
by the laxity of `cat` (`catLax`) and of `π₁` (`prodCompFst`). -/
theorem prefixLaxNatural (R : A ⟶ B) : L R ≫ «prefix» ≤ «prefix» ≫ L R :=
  calc L R ≫ «prefix» = (cat ≫ L R°)° ≫ π₁ := by rel_step [«prefix», L] (Lang.listRelator.map_recip R)
    _ ≤ ((L R° × L R°) ≫ cat)° ≫ π₁ := Core.Rel.comp_mono (Core.Rel.recip_mono (catLax R°)) le_rfl
    _ = cat° ≫ (L R × L R) ≫ π₁ := by rel_step [L] (Lang.listRelator.map_recip R)
    _ ≤ cat° ≫ π₁ ≫ L R := Core.Rel.comp_mono le_rfl (prodCompFst (L R) (L R))
    _ = «prefix» ≫ L R := by rel_step [«prefix»] rfl

end Rel.Programs.Aop
