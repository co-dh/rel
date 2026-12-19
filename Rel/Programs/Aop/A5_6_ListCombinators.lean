module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Programs.Aop.S2_10

@[expose] public section

rel_module

/-! # List-combinator laws of freyd §5.6, as Lean declarations

List-combinator laws of freyd `AOP/A5_6_ListCombinators.lean` (05-datatypes.typ) whose proof is a calc of the `Prog`
laws. The other rows restate a hooked law at an instance, and their `Tm` proofs stay in
`Rel/Lang/Laws/AopA5_6_ListCombinators.lean`:

- `Λ_prod_ni_cons` (05:648) is `absorption`; `Λ_proj_ni` (05:657) is `lamFusion` at `π₂`; `prod_ni_union_dist` (05:647)
  is `Core.Rel.comp_union`; `prod_ni_union_slide` (05:656) is one rewrite by `prodNiProjSlide`; `subseq_alg_sum_map`
  and `subseq_alg_sum_junc` (05:675, 679) are `Core.Rel.sumMap_junc`; `subseq_alg_Λ_nil` (05:693) is `lamOfMap` at `nil`.
- `setify_cpr`, `setify_cpl`, `setify_cpp` (05:587-588, `Tm.setifyCpr_den` …) and `subseq_cata` (05:547,
  `Tm.subseqCata_den`): `cpr`, `cpl`, `cpp` are `loop`s whose state keeps the argument the step reads, and the proofs
  go through the list model (`cprDen_iff`, `setLamDen_transfer`); no calc of point-free laws reaches them.
- Not in freyd's relational reach (power-object `cup`, `powerRel`, pointwise iffs, definitions as the very fold):
  `alphaR_eq_junc`, `concat_cata`, `sum_cata_nat`, `list_cata`, `cplist_cata`, `cp_list`, `cp_list_alg`,
  `setify_ni_iff`, `partition_concat`, `concat_glue`, `segment_eq`, `suffix_cat`, `prefix_cat`, `prefix_cata`,
  `prefix_cancel`, `prefixP_iff_append`, `length_cata`, `pair_sum_length_cata`, `total_eq`, `listRelator_obj`,
  `subseq_alg_Λ_junc` (`lamJunc`), `subseq_alg_join`, `Λ_prod_ni_union`, `subseq_alg_transpose`, `Λ_subseq`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A A' B B' C D : Obj}

/-- Companion (5.6.1c), p.27 (Freyd.Alg.RelSet.ListRel.prod_ni_proj_slide): `(𝟙 × ∋) π₂ = π₂ ∋`, the law `(R × S) π₂ ⊑ π₂ S` at `R := 𝟙`, an equality because
    `𝟙` is entire; stronger form: any `R` for `∋`. -/
theorem prodNiProjSlide (R : C ⟶ D) : (𝟙 × R : B × C ⟶ B × D) ≫ π₂ = π₂ ≫ R := calc
  (𝟙 × R : B × C ⟶ B × D) ≫ π₂ = π₂ ≫ R := by rel_step [] (prodCompSndEntire R (domId (A := B)))

/-- `⊥` is simple: `⊥° ⊥ = ⊥`, since `⊥° ≫ ·` is a left adjoint. -/
theorem botSimple : (⊥ : A ⟶ B)° ≫ ⊥ ≤ 𝟙 := calc
  (⊥ : A ⟶ B)° ≫ ⊥ = ⊥ := GaloisConnection.l_bot (Core.Rel.galois_ldiv (α := B.El) (β := A.El) (γ := B.El) ⊥°)
  _ ≤ 𝟙 := bot_le

/-- `nil = Λ(⊥) elems` is simple: both factors are. -/
theorem nilSimple : (nil : A ⟶ B.L)° ≫ nil ≤ 𝟙 := calc
  (nil : A ⟶ B.L)° ≫ nil = (Λ ⊥ ≫ elems)° ≫ (Λ ⊥ ≫ elems) := by rel_step [nil] rfl
  _ ≤ 𝟙 := simpleComp (lamSimple ⊥) elemsSimple

/-- `nil = Λ(⊥) elems` is entire: `Λ` of the simple `⊥` is, and `elems` is. -/
theorem nilEntire : dom (nil : A ⟶ B.L) = 𝟙 := calc
  dom (nil : A ⟶ B.L) = dom (Λ ⊥ ≫ elems) := by rel_step [nil] rfl
  _ = 𝟙 := entireComp (lamSimpleEntire botSimple) elemsEntire

/-- Companion (5.6.1b), p.27 (Freyd.Alg.RelSet.ListRel.subseq_alg_Λ): `Λ(F(∋) [nil, cons ∪ π₂]) = [nil Λ(𝟙), Λ((𝟙 × ∋) (cons ∪ π₂))]`, the set of lists the
    subseq algebra builds; `F(X) = 𝟏 + A × X` is written `[inl, (𝟙 × X) inr]`, so the row "F(X)=1+A×X" is the
    statement; `∋` on sets is `elems ∋`. -/
theorem subseqAlgLam :
    Λ ([inl, (𝟙 × (elems ≫ «∋»)) ≫ inr] ≫ [(nil : Obj.one ⟶ B.L), cons ⊔ π₂]) =
      [(nil : Obj.one ⟶ B.L) ≫ Λ 𝟙, Λ ((𝟙 × (elems ≫ «∋»)) ≫ (cons ⊔ π₂))] := calc
  Λ ([inl, (𝟙 × (elems ≫ «∋»)) ≫ inr] ≫ [(nil : Obj.one ⟶ B.L), cons ⊔ π₂])
      = Λ [(nil : Obj.one ⟶ B.L), (𝟙 × (elems ≫ «∋»)) ≫ (cons ⊔ π₂)] := by
    rel_step [] (Core.Rel.sumMap_junc 𝟙 (𝟙 × (elems ≫ «∋»)) (nil (A := Obj.one) (B := B)) (cons ⊔ π₂))
  _ = [Λ (nil : Obj.one ⟶ B.L), Λ ((𝟙 × (elems ≫ «∋»)) ≫ (cons ⊔ π₂))] := by
    rel_step [] (lamJunc (nil (A := Obj.one) (B := B)) ((𝟙 × (elems ≫ «∋»)) ≫ (cons ⊔ π₂)))
  _ = [(nil : Obj.one ⟶ B.L) ≫ Λ 𝟙, Λ ((𝟙 × (elems ≫ «∋»)) ≫ (cons ⊔ π₂))] := by
    rel_step [] (lamOfMap (A := Obj.one) (B := B.L) nil nilEntire nilSimple)

/-- Companion (5.6.1a), p.26: `cup ≜ Λ(π₁ ∋ ∪ π₂ ∋)`, the union of two sets; the prelude's `cup` is
    `(elems × elems) cat setify`, and this calc shows it is the companion's. -/
theorem cupDef : (cup : B.P × B.P ⟶ B.P) = Λ (π₁ ≫ elems ≫ «∋» ⊔ π₂ ≫ elems ≫ «∋») := calc
  (cup : B.P × B.P ⟶ B.P) = ((elems × elems) ≫ cat) ≫ Λ «∋» := by rel_step [cup, setify] rfl
  _ = Λ (((elems × elems) ≫ cat) ≫ «∋») := by
    rel_step [] (lamFusion (A := B.L) «∋» (entireComp (prodEntire elemsEntire elemsEntire) catEntire)
      (simpleComp (prodSimple elemsSimple elemsSimple) catSimple))
  _ = Λ ((elems × elems) ≫ (π₁ ≫ «∋» ⊔ π₂ ≫ «∋»)) := by rel_step [cat] (catMem (C := B))
  _ = Λ ((elems × elems) ≫ π₁ ≫ «∋» ⊔ (elems × elems) ≫ π₂ ≫ «∋») := by
    rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (elems (A := B) × elems (A := B)) (π₁ ≫ «∋») (π₂ ≫ «∋»))
  _ = Λ (π₁ ≫ elems ≫ «∋» ⊔ (elems × elems) ≫ π₂ ≫ «∋») := by rel_step [] (prodCompFstEntire (elems (A := B)) (elemsEntire (A := B)))
  _ = Λ (π₁ ≫ elems ≫ «∋» ⊔ π₂ ≫ elems ≫ «∋») := by rel_step [] (prodCompSndEntire (elems (A := B)) (elemsEntire (A := B)))

/-- Freyd.Alg.RelSet.ListRel.Λ_prod_ni_proj, the `π₂` operand of companion (5.6.1d), p.28: `Λ((𝟙 × R) π₂) = π₂ Λ(R)`
    by (5.6.1c) and `Λ` fusion with the map `π₂`; any `R` for `∋`. -/
theorem lamProdNiProj (R : C ⟶ D) : Λ ((𝟙 × R : B × C ⟶ B × D) ≫ π₂) = π₂ ≫ Λ R := calc
  Λ ((𝟙 × R : B × C ⟶ B × D) ≫ π₂) = Λ (π₂ ≫ R) := by rel_step [] (prodNiProjSlide (B := B) R)
  _ = π₂ ≫ Λ R := by rel_step [] (lamFusion R (outrEntire (A := B)) outrSimple)

end Rel.Programs.Aop

