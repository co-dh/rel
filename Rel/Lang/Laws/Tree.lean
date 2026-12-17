import Rel.Lang.Laws.Prog
import Rel.Lang.Laws.Lambek

/-! # Binary trees: the `μ` of a polynomial functor (B&dM §6.6, §9.3; architecture §8.1, the tip tree `A + X×X` and
the node tree `1 + X×(A×X)`)

A tree is `Obj.fix F`, its initial algebra `PF.initial F` (Lambek) and `F`'s relator `PF.relator F`, the sum and
product relators composed (`BiRelator.sum.comp`, `BiRelator.prod.comp`); so `fold_cancel`, `fold_unique` and
`fold_fusion` are `InitialAlgebra`'s, and `A6_TreeTip`'s `μ(G)` is `Obj.fix (tipF N)`, not a second tree. -/

namespace Rel
open Rel.Lang

/-- `F(X) = A + X×X`, the tip tree's functor (B&dM §9.3 `tree A`). -/
abbrev Prog.tipF (A : Obj) : PF Obj true := .sum (.const A) (.prod (.X 0) (.X 0) rfl) rfl
/-- `F(X) = 1 + X×(A×X)`, the node tree's functor (B&dM §6.6 `tree A ::= null | fork (tree A, A, tree A)`). -/
abbrev Prog.nodeF (A : Obj) : PF Obj true := .sum .one (.prod (.X 0) (.prod (.const A) (.X 0) rfl) rfl) rfl
/-- The tip tree `μ(A + X×X)`. -/
abbrev Obj.tipTree (A : Obj) : Obj := .fix (Prog.tipF A)
/-- The node tree `μ(1 + X×(A×X))`. -/
abbrev Obj.nodeTree (A : Obj) : Obj := .fix (Prog.nodeF A)

-- the trees, their functors, initial algebras and relators are Rel vocabulary, so a rel_module states a tree row
attribute [rel law] Obj.tipTree Obj.nodeTree Prog.tipF Prog.nodeF Rel.Lang.PF.initial Rel.Lang.PF.relator
  Rel.Lang.PF.membership
-- the laws a tree row cites: a simple fold (B&dM Cor 6.2), a simple map entering a pair, the pair of the projections
attribute [rel law] Core.InitialAlgebra.fold_simple Core.Rel.simple_comp_rpair Core.Rel.rpair_fst
  Core.Rel.inr_junc Core.Rel.junc_comp Core.Rel.sumMap_junc Core.BiRelator.map_comp

namespace Prog
variable {A B : Obj}

/-- `tip = inl α`. -/
@[rel law] def tip : A ⟶ A.tipTree := (inl : A ⟶ A + (A.tipTree × A.tipTree)) ≫ Core.Rel.graph (PF.initial (tipF A)).alpha
/-- `bin = inr α`. -/
@[rel law] def bin : A.tipTree × A.tipTree ⟶ A.tipTree := inr ≫ Core.Rel.graph (PF.initial (tipF A)).alpha
/-- `null = inl α`. -/
@[rel law] def null : Obj.one ⟶ A.nodeTree := (inl : Obj.one ⟶ Obj.one + (A.nodeTree × (A × A.nodeTree))) ≫ Core.Rel.graph (PF.initial (nodeF A)).alpha
/-- `fork = inr α`. -/
@[rel law] def fork : A.nodeTree × (A × A.nodeTree) ⟶ A.nodeTree := (inr : _ ⟶ Obj.one + (A.nodeTree × (A × A.nodeTree))) ≫ Core.Rel.graph (PF.initial (nodeF A)).alpha

/-- At a tip the fold is its algebra's left summand (cancellation, B&dM 6.1): `tip ⦇h⦈ = inl h`. -/
@[rel law] theorem tipFold (h : A + (B × B) ⟶ B) : tip ≫ (PF.initial (tipF A)).fold h = inl ≫ h :=
  calc tip ≫ (PF.initial (tipF A)).fold h
    -- cancellation `α ⦇h⦈ = F(⦇h⦈) h`
    _ = inl ≫ Sum.LiftRel 𝟙 ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h) ≫ h := by
        rel_step [tip] ((PF.initial (tipF A)).fold_cancel h)
    -- `F(X) = [inl, (X × X) inr]`
    _ = inl ≫ [inl, ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h) ≫ inr] ≫ h := by
        rel_step [junc, inl, inr, prod] (junc_inl_eq_liftRel (α := A.El) ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h))
    -- `inl [R, S] = R`
    _ = inl ≫ h := by rel_step [junc, inl, inr, prod] (Core.Rel.inl_junc (Core.Rel.inl : _root_.Rel A.El _)
          (Core.Rel.rprodMap ((PF.initial (tipF A)).fold h) ((PF.initial (tipF A)).fold h) ≫ Core.Rel.inr))

/-- At a bin the fold folds both subtrees and takes the right summand (cancellation, B&dM 6.1):
    `bin ⦇h⦈ = (⦇h⦈ × ⦇h⦈) inr h`. -/
@[rel law] theorem binFold (h : A + (B × B) ⟶ B) :
    bin ≫ (PF.initial (tipF A)).fold h = ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h) ≫ inr ≫ h :=
  calc bin ≫ (PF.initial (tipF A)).fold h
    -- cancellation `α ⦇h⦈ = F(⦇h⦈) h`
    _ = inr ≫ Sum.LiftRel 𝟙 ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h) ≫ h := by
        rel_step [bin] ((PF.initial (tipF A)).fold_cancel h)
    -- `F(X) = [inl, (X × X) inr]`
    _ = inr ≫ [inl, ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h) ≫ inr] ≫ h := by
        rel_step [junc, inl, inr, prod] (junc_inl_eq_liftRel (α := A.El) ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h))
    -- `inr [R, S] = S`
    _ = ((PF.initial (tipF A)).fold h × (PF.initial (tipF A)).fold h) ≫ inr ≫ h := by
        rel_step [junc, inl, inr, prod] (Core.Rel.inr_junc (Core.Rel.inl : _root_.Rel A.El _)
          (Core.Rel.rprodMap ((PF.initial (tipF A)).fold h) ((PF.initial (tipF A)).fold h) ≫ Core.Rel.inr))

end Prog
end Rel
