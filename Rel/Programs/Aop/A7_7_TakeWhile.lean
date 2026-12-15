import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.AopA7_7_TakeWhile
import Rel.Programs.Aop.A5_6_ListCombinators

rel_module

/-! # takewhile as a fold, freyd §7.7 (B&dM Ex 7.39), as Lean declarations

Rows of freyd `AOP/A7_7_TakeWhile.lean` (07-optimisation.typ) whose proof is a calc of laws. `prefC` (the prefixes,
`⦇nil, discNil ⊔ cons⦈ʳ`) and `discNil` (freyd's `⊸ nil`) are defined in `Rel/Lang/Laws/AopA7_7_TakeWhile.lean`, beside
the laws that read list cells or set members and so are proved pointwise there, for any `p` (freyd assumes `p`
coreflexive) and any `Q` in place of `R°`:

- `takewhile_alg` (07:528) is `takewhileAlg`, `foldrUP` at its premise `takewhile_alg_comm` (07:534), which is stated as
  the premise's two halves `takewhileNil` and `takewhileCons`: citing an iff's direction is no calc step.
- `takewhile_mono_disc` (07:592) is `takewhileMonoDisc`, `takewhile_mono_slide` (07:596) `takewhileMonoSlide`,
  `takewhile_simple` (07:672) `takewhileSimple`; `nilKeep` turns `Q` keeping `[]` into `nil ≤ nil Q` at any source.
- Not ported: `takewhile_mono_nil` (07:470) is the order fact of `R = length ≤ length°` (no universe at `[α]`), here the
  premise `nil° nil ≤ Q`; `discNil_apply` (07:454) is a pointwise fact with no relation statement (`nil_iff`);
  `takewhile_cata_le` (07:655) and `takewhile_step` (07:616) need `R = length ≤ length°` and host list recursion;
  `takewhile_entire` (07:675) needs `dom` of the fold over host list types; `takewhile_eq_cata` (07:422) is
  `List.takeWhile` equality, no relation form. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- companion 7.2.4d (p.56), the cons branch of `F(R°)S ⊑ SR°` for takewhile's algebra, for any `p` and any `Q` that
`cons` commutes past and that keeps `[]` (the book's `Q = R°`). -/
theorem takewhileMonoCons (p : A ⟶ A) (Q : A.L ⟶ A.L) (hQ : ⟨π₁, π₂ ≫ Q⟩ ≫ cons ≤ cons ≫ Q)
    (hN : (discNil : A × A.L ⟶ A.L) ≤ discNil ≫ Q) :
    ⟨π₁, π₂ ≫ Q⟩ ≫ (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil) ≤ (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil) ≫ Q := calc
  ⟨π₁, π₂ ≫ Q⟩ ≫ (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil)
  -- composition over ∪
  _ = ⟨π₁, π₂ ≫ Q⟩ ≫ ⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ ⟨π₁, π₂ ≫ Q⟩ ≫ discNil := by
    rel_step [] (Core.Rel.comp_union (pair π₁ (π₂ ≫ Q)) (pair (π₁ ≫ p) π₂ ≫ cons) discNil)
  -- relator: (𝟙 × Q)(p × 𝟙) = p × Q
  _ = ⟨π₁ ≫ p, π₂ ≫ Q⟩ ≫ cons ⊔ ⟨π₁, π₂ ≫ Q⟩ ≫ discNil := by
    rel_step [pair, π₁, π₂, prod] (Core.Rel.rpair_rprodMap π₁ (π₂ ≫ Q) p 𝟙)
  -- ⊸ nil is greatest
  _ ≤ ⟨π₁ ≫ p, π₂ ≫ Q⟩ ≫ cons ⊔ discNil := by rel_step [] (takewhileMonoDisc Q)
  -- cons keeps the length: (p × Q)cons ⊑ (p × 𝟙)cons Q
  _ ≤ (⟨π₁ ≫ p, π₂⟩ ≫ cons) ≫ Q ⊔ discNil := by rel_step [] (takewhileMonoSlide p Q hQ)
  -- nil Q = nil
  _ ≤ (⟨π₁ ≫ p, π₂⟩ ≫ cons) ≫ Q ⊔ discNil ≫ Q := by rel_step [] hN
  -- composition over ∪
  _ = (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil) ≫ Q := by rel_step [] (Core.Rel.union_comp (pair (π₁ ≫ p) π₂ ≫ cons) discNil Q)

/-- companion 7.2.4d (p.56), both branches: takewhile's algebra `[nil, (p × 𝟙)cons ∪ ⊸nil]` is monotone on `Q`
(stronger form: any `Q` that `cons` commutes past and that keeps `[]`, `R°` for `R = length ≤ length°` an instance). -/
theorem takewhileMono (p : A ⟶ A) (Q : A.L ⟶ A.L) (hQ : ⟨π₁, π₂ ≫ Q⟩ ≫ cons ≤ cons ≫ Q)
    (hNil : (nil : Obj.one ⟶ A.L)° ≫ nil ≤ Q) :
    [(𝟙 : Obj.one ⟶ Obj.one) ≫ inl, ⟨π₁, π₂ ≫ Q⟩ ≫ inr] ≫ [(nil : Obj.one ⟶ A.L), (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil)] ≤
      [(nil : Obj.one ⟶ A.L), (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil)] ≫ Q := calc
  [(𝟙 : Obj.one ⟶ Obj.one) ≫ inl, ⟨π₁, π₂ ≫ Q⟩ ≫ inr] ≫ [(nil : Obj.one ⟶ A.L), (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil)]
  -- coproduct of maps: (R + S)[T, U] = [RT, SU]
  _ = [(𝟙 : Obj.one ⟶ Obj.one) ≫ (nil : Obj.one ⟶ A.L), ⟨π₁, π₂ ≫ Q⟩ ≫ (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil)] := by
    rel_step [] (Core.Rel.sumMap_junc 𝟙 (pair π₁ (π₂ ≫ Q)) (nil (A := Obj.one) (B := A)) (pair (π₁ ≫ p) π₂ ≫ cons ⊔ discNil))
  -- the nil branch: nil ⊑ nil Q
  _ ≤ [(nil : Obj.one ⟶ A.L) ≫ Q, ⟨π₁, π₂ ≫ Q⟩ ≫ (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil)] := by rel_step [] (nilKeep (A := Obj.one) Q hNil)
  -- the cons branch
  _ ≤ [(nil : Obj.one ⟶ A.L) ≫ Q, (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil) ≫ Q] := by
    rel_step [] (takewhileMonoCons p Q hQ (nilKeep (A := A × A.L) Q hNil))
  -- [R, S]Z = [RZ, SZ]
  _ = [(nil : Obj.one ⟶ A.L), (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil)] ≫ Q := by
    rel_step [] (Core.Rel.junc_comp (nil (A := Obj.one) (B := A)) (pair (π₁ ≫ p) π₂ ≫ cons ⊔ discNil) Q)

end Rel.Programs.Aop
