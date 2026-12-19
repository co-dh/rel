module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.Laws.AopA7_7_TakeWhile
public import Rel.Programs.Aop.A5_6_ListCombinators

@[expose] public section

rel_module

/-! # takewhile as a fold, freyd §7.7 (B&dM Ex 7.39), as Lean declarations

Rows of freyd `AOP/A7_7_TakeWhile.lean` (07-optimisation.typ) whose proof is a calc of laws. `prefC` (the prefixes,
`⦇nil, discNil ⊔ cons⦈ʳ`) and `discNil` (freyd's `⊸ nil`) are defined in `Rel/Lang/Laws/AopA7_7_TakeWhile.lean`, beside
the laws that read list cells or set members and so are proved pointwise there, for any `p` (freyd assumes `p`
coreflexive) and any `Q` in place of `R°`:

- `takewhile_alg` (07:528) is `takewhileAlg`, `foldrUP` at its premise `takewhile_alg_comm` (07:534), which is stated as
  the premise's two halves `takewhileNil` and `takewhileCons`: citing an iff's direction is no calc step.
- `takewhile_step` (07:616) is `takewhileStep`, for any `Q` that the cons branch beats strictly (`R°` an instance).
- `takewhile_mono_disc` (07:592) is `takewhileMonoDisc`, `takewhile_mono_slide` (07:596) `takewhileMonoSlide`,
  `takewhile_simple` (07:672) `takewhileSimple`; `nilKeep` turns `Q` keeping `[]` into `nil ≤ nil Q` at any source.
- Not ported: `takewhile_mono_nil` (07:470) is the order fact of `R = length ≤ length°` (no universe at `[α]`), here the
  premise `nil° nil ≤ Q`; `discNil_apply` (07:454) is a pointwise fact with no relation statement (`nil_iff`);
  `takewhile_cata_le` (07:655) needs `R = length ≤ length°` and host list recursion;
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
    rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (pair π₁ (π₂ ≫ Q)) (pair (π₁ ≫ p) π₂ ≫ cons) discNil)
  -- relator: (𝟙 × Q)(p × 𝟙) = p × Q
  _ = ⟨π₁ ≫ p, π₂ ≫ Q⟩ ≫ cons ⊔ ⟨π₁, π₂ ≫ Q⟩ ≫ discNil := by
    rel_step [] (Core.Rel.rpair_rprodMap π₁ (π₂ ≫ Q) p 𝟙)
  -- ⊸ nil is greatest
  _ ≤ ⟨π₁ ≫ p, π₂ ≫ Q⟩ ≫ cons ⊔ discNil := by rel_step [] (takewhileMonoDisc Q)
  -- cons keeps the length: (p × Q)cons ⊑ (p × 𝟙)cons Q
  _ ≤ (⟨π₁ ≫ p, π₂⟩ ≫ cons) ≫ Q ⊔ discNil := by rel_step [] (takewhileMonoSlide p Q hQ)
  -- nil Q = nil
  _ ≤ (⟨π₁ ≫ p, π₂⟩ ≫ cons) ≫ Q ⊔ discNil ≫ Q := by rel_step [] hN
  -- composition over ∪
  _ = (⟨π₁ ≫ p, π₂⟩ ≫ cons ⊔ discNil) ≫ Q := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (pair (π₁ ≫ p) π₂ ≫ cons) discNil Q)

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

/-- companion takewhile-step (B&dM Ex 7.39, 07:616, p.56): `takewhile p`'s greedy step `Λ((p × 𝟙)cons ∪ ⊸nil) est(R°)`
is the prelude's step, stronger form: `p` any relation (its test `dom(π₁ p)`) and `Q` any relation that the cons
branch beats strictly over `nil` (`nil° cons ⊑ (Q ∪ 𝟙)°`, `nil° cons ∩ (Q ∪ 𝟙) = 𝟘`; `Q = R°` for
`R = length ≤ length°` an instance). The companion's junc and nil steps have no counterpart: rel's fold takes the
seed `nil` and the step apart. -/
theorem takewhileStep (p : A ⟶ A) (Q : A.L ⟶ A.L) (hb : (nil : A × A.L ⟶ A.L)° ≫ cons ≤ (Q ⊔ 𝟙)°)
    (hs : ((nil : A × A.L ⟶ A.L)° ≫ cons) ⊓ (Q ⊔ 𝟙) = ⊥) :
    Λ (dom (π₁ ≫ p) ≫ cons ⊔ nil) ≫ est Q = dom (π₁ ≫ p) ≫ cons ⊔ (𝟙 - dom (π₁ ≫ p)) ≫ nil := calc
  Λ (dom (π₁ ≫ p) ≫ cons ⊔ nil) ≫ est Q
  -- (7.5) on arrays: Λ(S) est(Q) is Core's
  _ = Core.PowerAllegory.lam (C := Core.RelObj) (X := .of (A × A.L).El) (Y := .of A.L.El) (dom (π₁ ≫ p) ≫ cons ⊔ nil) ≫
      Core.PowerAllegory.est (C := Core.RelObj) Q := by
    rel_step [est] (lamEst (dom (π₁ ≫ p) ≫ cons ⊔ nil) Q (lamUnionDom (lamCompDom (lamSimpleEntire (domSimple (π₁ ≫ p)))
      (lamSimpleEntire consSimple)) (lamSimpleEntire nilSimple)))
  -- est of a two-branch join over the partition dom(π₁ p) ∪ (𝟙 - dom(π₁ p)) = 𝟙, cons beating nil strictly
  _ = dom (π₁ ≫ p) ≫ cons ⊔ (𝟙 - dom (π₁ ≫ p)) ≫ nil := by
    rel_step [] (Core.PowerAllegory.lam_sup_comp_est (C := Core.RelObj) Q consSimple nilSimple hb hs (idLeOfEntire consEntire)
      (sup_sdiff_cancel_right (domLeId (π₁ ≫ p))) inf_sdiff_self_right)

end Rel.Programs.Aop

