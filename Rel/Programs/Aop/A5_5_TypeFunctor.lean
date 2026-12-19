module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # The list type functor of freyd §5.5 (`AOP/A5_5_TypeFunctor.lean`), as Lean declarations

freyd's generic `F(R)` read at lists is the list relator `L`, its catamorphism the left fold, `α` the pair `nil`, `snoc`.
`typeMap_id`, `typeMap_comp` and `typeMap_recip` are the `Core.Relator` fields `map_id`, `map_comp`, `map_recip` of
`Lang.listRelator`, hooked as laws in `Rel/Lang/Laws/Prog.lean`, so none is restated. Not ported: `typeMap_defn` and
`tri_defn` (definitions, no law); `typeMap_fusion_cancel` (the conjunction of fusion and `foldLCancel`); `alphaT_natural`
and `alpha_natural_split` (the same statement as `alphaNatSnoc`); the `nil` component of `alpha_natural` (ListFix's
`nilF`); `tri_cata_fusion` (Horner's rule with a relational `f`, not attempted). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.alpha_natural (02-categories:144), snoc component: `snoc` is natural for the list relator. -/
theorem alphaNatSnoc (f : A ⟶ B) : snoc ≫ L f = (L f × f) ≫ snoc := calc
  snoc ≫ L f = Row.snoc ≫ L f := by rel_step [snoc, cat] (snocRow (A := A))
  _ = (L f × f) ≫ Row.snoc := snocNat f
  _ = (L f × f) ≫ snoc := by rel_step [snoc, cat] (snocRow (A := B))

end Rel.Programs.Aop
