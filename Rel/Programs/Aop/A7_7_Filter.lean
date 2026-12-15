import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §7.7 (`AOP/A7_7_Filter.lean`, `filter` as a greedy fold), as Lean declarations

Not ported:
- filter_alg_comm (07-optimisation.typ:538): a list induction (`Rel.Lang.filtSubseq_fix`); a point-free proof needs
  fusion of `L(p)` into the subsequence fold, which Laws/Prog does not have.
- filter_alg (539): `foldrUP` at filter_alg_comm, so it waits on that row.
- the definition `subseqC ≜ ⦇nil, cons ⊔ π₂⦈ʳ`: only filter_alg_comm and filter_alg used it.
- filter_cata_le (1000), filter_entire (1014), filter_eq_cata (880), filter_simple (1015), filter_step (955): host
  types List/Nat/Decidable, and `filter` needs `R = length ≤ length°`, which has no universe at `[α]`.
- filter_mono_cons (946), id_le_pi2_lenLE_cons (919): a Lean function `fun q => q.2` and the length preorder. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- companion 7.2.6b (p.63): the cons branch of `F(R°)S ⊑ SR°` for filter's algebra `S = (p × 𝟙)cons ∪ π₂`,
stronger form: `p` is any relation and `Q` any relation past which `cons` commutes (the book's `Q = R°`). -/
theorem filterMono (p : A ⟶ A) (Q : A.L ⟶ A.L) (hQ : (𝟙 × Q) ≫ cons ≤ cons ≫ Q) :
    (𝟙 × Q) ≫ ((p × 𝟙) ≫ cons ⊔ π₂) ≤ ((p × 𝟙) ≫ cons ⊔ π₂) ≫ Q :=
  calc (𝟙 × Q) ≫ ((p × 𝟙) ≫ cons ⊔ π₂)
      -- composition over ∪
      _ = (𝟙 × Q) ≫ (p × 𝟙) ≫ cons ⊔ (𝟙 × Q) ≫ π₂ := by
        rel_step [] (Core.Rel.comp_union (𝟙 × Q) ((p × 𝟙) ≫ cons) π₂)
      -- relator: (𝟙 × Q)(p × 𝟙) = p × Q
      _ = (p × Q) ≫ cons ⊔ (𝟙 × Q) ≫ π₂ := by rel_step [prod] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 p Q 𝟙)
      -- (𝟙 × Q)π₂ ⊑ π₂Q
      _ ≤ (p × Q) ≫ cons ⊔ π₂ ≫ Q := by rel_step [] (prodCompSnd (A := A) 𝟙 Q)
      -- (p × Q)cons ⊑ (p × 𝟙)cons Q: relator p × Q = (p × 𝟙)(𝟙 × Q), then cons keeps the length
      _ = (p × 𝟙) ≫ (𝟙 × Q) ≫ cons ⊔ π₂ ≫ Q := by
        rel_step [prod] (Core.BiRelator.prod.map_comp (α := A.El) p 𝟙 𝟙 Q)
      _ ≤ (p × 𝟙) ≫ cons ≫ Q ⊔ π₂ ≫ Q := by rel_step [] hQ
      -- composition over ∪
      _ = ((p × 𝟙) ≫ cons ⊔ π₂) ≫ Q := by rel_step [] (Core.Rel.union_comp ((p × 𝟙) ≫ cons) π₂ Q)

end Rel.Programs.Aop
