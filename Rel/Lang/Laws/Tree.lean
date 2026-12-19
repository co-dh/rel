module

public import Rel.Lang.Laws.Prog
public import Rel.Lang.Laws.Lambek

@[expose] public section

/-! # Binary trees: the `μ` of a polynomial functor (B&dM §6.6, §9.3; architecture §8.1, the tip tree `A + X×X` and
the node tree `1 + (X×A)×X`)

A tree is `Obj.fix F`, its initial algebra `PF.initial F` (Lambek) and `F`'s relator `PF.relator F`, the sum and
product relators composed (`BiRelator.sum.comp`, `BiRelator.prod.comp`); so `fold_cancel`, `fold_unique` and
`fold_fusion` are `InitialAlgebra`'s, and B&dM §6's tip tree `μ(G)`, `G(X) = N + X×X`, is `Obj.fix (tipF N)`. -/

namespace Rel
open Rel.Lang

/-- `F(X) = A + X×X`, the tip tree's functor (B&dM §9.3 `tree A`). -/
abbrev Prog.tipF (A : Obj) : PF Obj true := .sum (.const A) (.prod (.X 0) (.X 0) rfl) rfl
/-- `F(X) = 1 + (X×A)×X`, the node tree's functor (B&dM §6.6 `tree A ::= null | fork (tree A, A, tree A)`); the
    triple nests left, as quicksort's `join : (A.L × A) × A.L ⟶ A.L`, so `[nil, join]` is its algebra unchanged. -/
abbrev Prog.nodeF (A : Obj) : PF Obj true := .sum .one (.prod (.prod (.X 0) (.const A) rfl) (.X 0) rfl) rfl
/-- The tip tree `μ(A + X×X)`. -/
abbrev Obj.tipTree (A : Obj) : Obj := .fix (Prog.tipF A)
/-- The node tree `μ(1 + (X×A)×X)`. -/
abbrev Obj.nodeTree (A : Obj) : Obj := .fix (Prog.nodeF A)

-- the trees, their functors, initial algebras and relators are Rel vocabulary, so a rel_module states a tree row
attribute [rel law] Obj.tipTree Obj.nodeTree Prog.tipF Prog.nodeF Rel.Lang.PF.initial Rel.Lang.PF.relator
  Rel.Lang.PF.membership
-- `PF` is the one way to name a polynomial functor (`Obj.fix` holds one), so a rel_module declares its own
attribute [rel law] Rel.Lang.PF Rel.Lang.PF.one Rel.Lang.PF.const Rel.Lang.PF.X Rel.Lang.PF.sum Rel.Lang.PF.prod

namespace Prog
variable {A B : Obj}

/-- `⦇h⦈ : tree A ⟶ B`, the tip tree's fold (B&dM 6.1), `PF.initial`'s; the tree is read from `h : A + (B × B) ⟶ B`. -/
@[rel law] abbrev foldTip (h : A + (B × B) ⟶ B) : A.tipTree ⟶ B := (PF.initial (tipF A)).fold h
scoped notation "⦇" h "⦈" => foldTip h

/-- `⦇h⦈ : nodeTree A ⟶ B`, the node tree's fold (B&dM 6.1), `PF.initial`'s, read from `h : 1 + (B × A) × B ⟶ B`. -/
@[rel law] abbrev foldNode (h : Obj.one + ((B × A) × B) ⟶ B) : A.nodeTree ⟶ B := (PF.initial (nodeF A)).fold h

/-- `tip = inl α`. -/
@[rel law] def tip : A ⟶ A.tipTree :=
  (inl : A ⟶ A + (A.tipTree × A.tipTree)) ≫ Core.Rel.graph (PF.initial (tipF A)).alpha
/-- `bin = inr α`. -/
@[rel law] def bin : A.tipTree × A.tipTree ⟶ A.tipTree := inr ≫ Core.Rel.graph (PF.initial (tipF A)).alpha
/-- `null = inl α`. -/
@[rel law] def null : Obj.one ⟶ A.nodeTree :=
  (inl : Obj.one ⟶ Obj.one + ((A.nodeTree × A) × A.nodeTree)) ≫ Core.Rel.graph (PF.initial (nodeF A)).alpha
/-- `fork = inr α`. -/
@[rel law] def fork : (A.nodeTree × A) × A.nodeTree ⟶ A.nodeTree :=
  (inr : _ ⟶ Obj.one + ((A.nodeTree × A) × A.nodeTree)) ≫ Core.Rel.graph (PF.initial (nodeF A)).alpha

/-- At a tip the fold is its algebra's left summand (cancellation, B&dM 6.1): `tip ⦇h⦈ = inl h`.
    Companion §3.2.1 (Depth of a tree), its fold row, `algprog-companion.pdf` p. 15 (`RelSet.TT.cataTreeFold_tip`). -/
@[rel law] theorem tipFold (h : A + (B × B) ⟶ B) : tip ≫ ⦇h⦈ = inl ≫ h :=
  calc tip ≫ ⦇h⦈
    -- cancellation `α ⦇h⦈ = F(⦇h⦈) h`, `F(X) = 𝟙 + (X × X)`
    _ = inl ≫ Sum.LiftRel 𝟙 (⦇h⦈ × ⦇h⦈) ≫ h := by rel_step [tip, foldTip] ((PF.initial (tipF A)).fold_cancel h)
    -- `inl (R + S) = R inl`
    _ = inl ≫ h := by rel_step [] (Core.Rel.inl_liftRel (𝟙 : A ⟶ A) (⦇h⦈ × ⦇h⦈))

/-- At a bin the fold folds both subtrees and takes the right summand (cancellation, B&dM 6.1):
    `bin ⦇h⦈ = (⦇h⦈ × ⦇h⦈) inr h`. 
    Companion §3.2.1 (Depth of a tree), its fold row, `algprog-companion.pdf` p. 15 (`RelSet.TT.cataTreeFold_bin`). -/
@[rel law] theorem binFold (h : A + (B × B) ⟶ B) : bin ≫ ⦇h⦈ = (⦇h⦈ × ⦇h⦈) ≫ inr ≫ h :=
  calc bin ≫ ⦇h⦈
    -- cancellation `α ⦇h⦈ = F(⦇h⦈) h`, `F(X) = 𝟙 + (X × X)`
    _ = inr ≫ Sum.LiftRel 𝟙 (⦇h⦈ × ⦇h⦈) ≫ h := by rel_step [bin, foldTip] ((PF.initial (tipF A)).fold_cancel h)
    -- `inr (R + S) = S inr`
    _ = (⦇h⦈ × ⦇h⦈) ≫ inr ≫ h := by rel_step [] (Core.Rel.inr_liftRel (𝟙 : A ⟶ A) (⦇h⦈ × ⦇h⦈))

/-- The node tree's hylomorphism (B&dM §6.3, Theorem 6.2, p.142; freyd `hylo_fixed`): `⦇S⦈° ⦇T⦈ = S° F(⦇S⦈° ⦇T⦈) T`
    with `F(X) = 𝟙 + (X × 𝟙) × X` spelt as the junction `[𝟙 inl, ((X × 𝟙) × X) inr]`, so a program's `[nil, join]` meets
    it by `sumMap_junc`: `InitialAlgebra.recip_fold_comp_fold` at `PF.initial (nodeF A)`, then the sum relator as a junction. -/
@[rel law] theorem foldNodeHylo {C : Obj} (S : Obj.one + ((B × A) × B) ⟶ B) (T : Obj.one + ((C × A) × C) ⟶ C) :
    (foldNode S)° ≫ foldNode T = S° ≫ [𝟙 ≫ inl, ((((foldNode S)° ≫ foldNode T) × 𝟙) × ((foldNode S)° ≫ foldNode T)) ≫ inr] ≫ T :=
  calc (foldNode S)° ≫ foldNode T
    _ = S° ≫ Sum.LiftRel 𝟙 ((((foldNode S)° ≫ foldNode T) × 𝟙) × ((foldNode S)° ≫ foldNode T)) ≫ T := (PF.initial (nodeF A)).recip_fold_comp_fold S T
    _ = S° ≫ [𝟙 ≫ inl, ((((foldNode S)° ≫ foldNode T) × 𝟙) × ((foldNode S)° ≫ foldNode T)) ≫ inr] ≫ T := by
        rel_step [] (Core.Rel.junc_inl_inr_eq_liftRel (𝟙 : Obj.one ⟶ Obj.one) ((((foldNode S)° ≫ foldNode T) × (𝟙 : A ⟶ A)) × ((foldNode S)° ≫ foldNode T)))

end Prog
end Rel
