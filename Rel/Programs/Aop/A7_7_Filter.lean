module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.Laws.AopA7_7_TakeWhile

@[expose] public section

rel_module

/-! # Laws of freyd §7.7 (`AOP/A7_7_Filter.lean`, `filter` as a greedy fold), as Lean declarations

Not ported:
- filter_alg_comm (07-optimisation.typ:538): a list induction (`Rel.Lang.filtSubseq_fix`); a point-free proof needs
  fusion of `L(p)` into the subsequence fold, which Laws/Prog does not have.
- filter_alg (539): `foldrUP` at filter_alg_comm, so it waits on that row.
- the definition `subseqC ≜ ⦇nil, cons ⊔ π₂⦈ʳ`: only filter_alg_comm and filter_alg used it.
- filter_cata_le (1000), filter_entire (1014), filter_eq_cata (880), filter_simple (1015): host types
  List/Nat/Decidable, and `filter` needs `R = length ≤ length°`, which has no universe at `[α]`.

Ported: filter_step (955) is `filterStep`, for any `Q` that the snoc branch beats strictly (`R°` an instance).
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
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (𝟙 × Q) ((p × 𝟙) ≫ cons) π₂)
      -- relator: (𝟙 × Q)(p × 𝟙) = p × Q
      _ = (p × Q) ≫ cons ⊔ (𝟙 × Q) ≫ π₂ := by rel_step [] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 p Q 𝟙)
      -- (𝟙 × Q)π₂ ⊑ π₂Q
      _ ≤ (p × Q) ≫ cons ⊔ π₂ ≫ Q := by rel_step [] (prodCompSnd (A := A) 𝟙 Q)
      -- (p × Q)cons ⊑ (p × 𝟙)cons Q: relator p × Q = (p × 𝟙)(𝟙 × Q), then cons keeps the length
      _ = (p × 𝟙) ≫ (𝟙 × Q) ≫ cons ⊔ π₂ ≫ Q := by
        rel_step [] (Core.BiRelator.prod.map_comp (α := A.El) p 𝟙 𝟙 Q)
      _ ≤ (p × 𝟙) ≫ cons ≫ Q ⊔ π₂ ≫ Q := by rel_step [] hQ
      -- composition over ∪
      _ = ((p × 𝟙) ≫ cons ⊔ π₂) ≫ Q := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) ((p × 𝟙) ≫ cons) π₂ Q)

/-- companion filter-step (B&dM Ex 7.41, p.63): `filter p`'s greedy step `Λ((𝟙 × p)snoc ∪ π₁) est(R°)` is the
prelude's snoc-form step, stronger form: `p` any relation (its test `dom(π₂ p)`) and `Q` any relation that the snoc
branch beats strictly over the `π₁` one (`π₁° snoc ⊑ (Q ∪ 𝟙)°`, `π₁° snoc ∩ (Q ∪ 𝟙) = 𝟘`; `Q = R°` for
`R = length ≤ length°` an instance). The companion's junc and nil steps have no counterpart: rel's fold takes the
seed `nil` and the step apart. -/
theorem filterStep (p : A ⟶ A) (Q : A.L ⟶ A.L) (hb : (π₁ : A.L × A ⟶ A.L)° ≫ snoc ≤ (Q ⊔ 𝟙)°)
    (hs : ((π₁ : A.L × A ⟶ A.L)° ≫ snoc) ⊓ (Q ⊔ 𝟙) = ⊥) :
    Λ (dom (π₂ ≫ p) ≫ snoc ⊔ π₁) ≫ est Q = dom (π₂ ≫ p) ≫ snoc ⊔ (𝟙 - dom (π₂ ≫ p)) ≫ π₁ := calc
  Λ (dom (π₂ ≫ p) ≫ snoc ⊔ π₁) ≫ est Q
  -- (7.5) on arrays: Λ(S) est(Q) is Core's
  _ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (A.L × A).El) (Y := .of A.L.El) (dom (π₂ ≫ p) ≫ snoc ⊔ π₁) ≫
      Core.PowerAllegory.est (C := Core.RelObj) Q := by
    rel_step [est] (lamEst (dom (π₂ ≫ p) ≫ snoc ⊔ π₁) Q (lamUnionDom (lamCompDom (lamSimpleEntire (domSimple (π₂ ≫ p)))
      (lamSimpleEntire snocSimple)) (lamSimpleEntire outlSimple)))
  -- est of a two-branch join over the partition dom(π₂ p) ∪ (𝟙 - dom(π₂ p)) = 𝟙, snoc beating π₁ strictly
  _ = dom (π₂ ≫ p) ≫ snoc ⊔ (𝟙 - dom (π₂ ≫ p)) ≫ π₁ := by
    rel_step [] (Core.PowerAllegory.lam_sup_comp_est (C := Core.RelObj) Q snocSimple outlSimple hb hs
      (idLeOfEntire snocEntire) (sup_sdiff_cancel_right (domLeId (π₂ ≫ p))) inf_sdiff_self_right)

end Rel.Programs.Aop

