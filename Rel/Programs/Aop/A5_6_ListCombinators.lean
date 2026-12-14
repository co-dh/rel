import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Programs.Aop.S2_10

rel_module

/-! # List-combinator laws of freyd §5.6, as Lean declarations

List-combinator laws of freyd `AOP/A5_6_ListCombinators.lean` (05-datatypes.typ) whose proof is a calc of the `Prog`
laws. The other rows restate a hooked law at an instance, and their `Tm` proofs stay in
`Rel/Lang/Laws/AopA5_6_ListCombinators.lean`:

- `Λ_prod_ni_cons` (05:648) is `absorption`; `Λ_proj_ni` (05:657) is `lamFusion` at `π₂`; `prod_ni_union_dist` (05:647)
  is `Core.Rel.comp_union`; `prod_ni_union_slide` (05:656) is one rewrite by `prodNiProjSlide`.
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

/-- Freyd.Alg.RelSet.ListRel.subseq_alg_sum_map and subseq_alg_sum_junc (05-datatypes.typ:675,679), stronger form:
    `R S P Q` any relations. -/
theorem sumMapJunc (R : A ⟶ B) (S : A' ⟶ B') (P : B ⟶ C) (Q : B' ⟶ C) :
    [R ≫ inl, S ≫ inr] ≫ [P, Q] = [R ≫ P, S ≫ Q] := calc
  [R ≫ inl, S ≫ inr] ≫ [P, Q] = [(R ≫ inl) ≫ [P, Q], (S ≫ inr) ≫ [P, Q]] := by rel_step [] (Core.Rel.junc_comp (R ≫ inl) (S ≫ inr) [P, Q])
  _ = [R ≫ P, (S ≫ inr) ≫ [P, Q]] := by rel_step [] (Core.Rel.inl_junc P Q)
  _ = [R ≫ P, S ≫ Q] := by rel_step [] (Core.Rel.inr_junc P Q)

/-- Freyd.Alg.RelSet.ListRel.prod_ni_proj_slide (05-datatypes.typ:701): `π₁` is entire, so `⟨π₁, S⟩ π₂` is `S`. -/
theorem prodNiProjSlide (S : B × C ⟶ D) : ⟨π₁, S⟩ ≫ π₂ = S := calc
  ⟨π₁, S⟩ ≫ π₂ = dom π₁ ≫ S := by rel_step [] (pairOutr (A := B) (C := B × C) π₁ S)
  _ = S := by rel_step [] (outlEntire (A := B) (B := C))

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

/-- Freyd.Alg.RelSet.ListRel.subseq_alg_Λ (05-datatypes.typ:660), with Λ_nil_singleton (05:695) its last step, `lamOfMap`
    at the map `nil`; stronger form: any `X` for `⟨π₁, π₂ ∋⟩` and any `S` for `cons ∪ π₂`. -/
theorem subseqAlgLam (X : A' ⟶ C) (S : C ⟶ B.L) :
    Λ ([𝟙 ≫ inl, X ≫ inr] ≫ [(nil : A ⟶ B.L), S]) = [(nil : A ⟶ B.L) ≫ Λ 𝟙, Λ (X ≫ S)] := calc
  Λ ([𝟙 ≫ inl, X ≫ inr] ≫ [(nil : A ⟶ B.L), S]) = Λ [𝟙 ≫ (nil : A ⟶ B.L), X ≫ S] := by
    rel_step [] (sumMapJunc (A := A) (B := A) (C := B.L) 𝟙 X nil S)
  _ = [Λ (𝟙 ≫ (nil : A ⟶ B.L)), Λ (X ≫ S)] := by rel_step [] (lamJunc (A := A) (C := B.L) (𝟙 ≫ nil) (X ≫ S))
  _ = [Λ (nil : A ⟶ B.L), Λ (X ≫ S)] := by rel_step [] rfl
  _ = [(nil : A ⟶ B.L) ≫ Λ 𝟙, Λ (X ≫ S)] := by rel_step [] (lamOfMap (A := A) (B := B.L) nil nilEntire nilSimple)

/-- Freyd.Alg.RelSet.ListRel.subseq_alg_Λ_nil (05-datatypes.typ:693), stronger form: any `U` for `Λ(T)`. -/
theorem subseqAlgLamNil (U : A' ⟶ B.L.P) : [Λ (nil : A ⟶ B.L), U] = [(nil : A ⟶ B.L) ≫ Λ 𝟙, U] := calc
  [Λ (nil : A ⟶ B.L), U] = [(nil : A ⟶ B.L) ≫ Λ 𝟙, U] := by rel_step [] (lamOfMap (A := A) (B := B.L) nil nilEntire nilSimple)

/-- Freyd.Alg.RelSet.ListRel.Λ_prod_ni_proj (05-datatypes.typ:653), stronger form: any `R` for `∋`, and `Λ(R)`
    stays on the right since `Λ(∋)` is not `𝟙` on an array that is not a set. -/
theorem lamProdNiProj (R : C ⟶ D) : Λ (⟨π₁, π₂ ≫ R⟩ ≫ π₂ : B × C ⟶ D) = π₂ ≫ Λ R := calc
  Λ (⟨π₁, π₂ ≫ R⟩ ≫ π₂ : B × C ⟶ D) = Λ (π₂ ≫ R) := by rel_step [] (prodNiProjSlide (B := B) (π₂ ≫ R))
  _ = π₂ ≫ Λ R := lamFusion R outrEntire outrSimple

end Rel.Programs.Aop
