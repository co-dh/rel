module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Fold laws of freyd §5.5 at the list functor (`AOP/A5_5_Leaf.lean`), as Lean declarations

The folds are the right folds `⦇e, f⦈ʳ` over `[nil, cons]`, where freyd's rows read `[nil, snoc]`.
`pair_relCata_eq_relCata_pair` and `relCata_mapAlg_cancel` are the fold laws `foldRPair` and `foldRCancel` of
`Rel/Lang/Laws/Prog.lean`, and `relCata_pair_beta` is the product law `pairOutl`, so none is restated;
`pair_eq_relCata_pair_iff` needs a relator variable, which Rel has not. Freyd's left-fold statements over `[nil, snoc]`
keep their pointwise proofs in `Rel/Lang/Laws/AopA5_5_Leaf.lean` (`Tm.pair_relCata_eq_relCata_pair_den`,
`Tm.relCata_mapAlg_cancel_den`, `Tm.pair_relCata_hom_den`), since Prog's fold laws are stated on the right fold. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C : Obj}

/-- Freyd.Alg.pair_relCata_hom, 03-applications.typ:43: the pair of two folds is a homomorphism into the paired
    algebra. -/
theorem pairFoldHom (e : Obj.one ⟶ B) (f : A × B ⟶ B) (e2 : Obj.one ⟶ C) (f2 : A × C ⟶ C) :
    [Λ (⊥ : Obj.one ⟶ A) ≫ elems, cons] ≫ ⟨⦇e, f⦈ʳ, ⦇e2, f2⦈ʳ⟩ =
      junc ⟨e, e2⟩ ((𝟙 × ⟨⦇e, f⦈ʳ, ⦇e2, f2⦈ʳ⟩) ≫ ⟨(𝟙 × π₁) ≫ f, (𝟙 × π₂) ≫ f2⟩) := calc
  [Λ (⊥ : Obj.one ⟶ A) ≫ elems, cons] ≫ ⟨⦇e, f⦈ʳ, ⦇e2, f2⦈ʳ⟩
      = [Λ (⊥ : Obj.one ⟶ A) ≫ elems, cons] ≫ ⦇⟨e, e2⟩, ⟨(𝟙 × π₁) ≫ f, (𝟙 × π₂) ≫ f2⟩⦈ʳ := by
        rel_step [] (foldRPair e f e2 f2)
  _ = junc ⟨e, e2⟩ ((𝟙 × ⦇⟨e, e2⟩, ⟨(𝟙 × π₁) ≫ f, (𝟙 × π₂) ≫ f2⟩⦈ʳ) ≫ ⟨(𝟙 × π₁) ≫ f, (𝟙 × π₂) ≫ f2⟩) :=
        foldRCancel _ _
  _ = junc ⟨e, e2⟩ ((𝟙 × ⟨⦇e, f⦈ʳ, ⦇e2, f2⦈ʳ⟩) ≫ ⟨(𝟙 × π₁) ≫ f, (𝟙 × π₂) ≫ f2⟩) := by
        rel_step [] (foldRPair e f e2 f2)

end Rel.Programs.Aop
