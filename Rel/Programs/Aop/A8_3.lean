import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §8.3 (`AOP/A8_3.lean`) as Lean declarations -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.RelSet.sort_comp_minL_le (08-thinning.typ): `Λ(∋)° C Λ(∋) elems est(Q) ⊑ elems est(Q)`, `C` coreflexive
    (`ordered(≼)`): the list read back from its set is the list itself. -/
theorem sortCompMinLLe (C : A.L ⟶ A.L) (Q : A ⟶ A) (hC : C ≤ 𝟙) :
    (Λ ∋)° ≫ (C ≫ (Λ ∋ ≫ (elems ≫ est Q))) ≤ elems ≫ est Q :=
  calc (Λ ∋)° ≫ (C ≫ (Λ ∋ ≫ (elems ≫ est Q))) ≤ (Λ ∋)° ≫ (𝟙 ≫ (Λ ∋ ≫ (elems ≫ est Q))) :=
        Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono hC le_rfl)
    _ = ((Λ ∋)° ≫ Λ ∋) ≫ (elems ≫ est Q) := by rel_step [] rfl
    _ ≤ 𝟙 ≫ (elems ≫ est Q) := Core.Rel.comp_mono (lamSimple ∋) le_rfl
    _ = elems ≫ est Q := by rel_step [] rfl

/-- Freyd.Alg.RelSet.sort_comp_thinL_le (08-thinning.typ): `X Λ(∋)° C ((Λ(∋) T Λ(∋)°) ∩ S) ⊑ X T Λ(∋)° C`, `C`
    coreflexive (`ordered(≼)`), `C S ⊑ S C` (`subseq`); stated for any `T`, freyd's `thin(Q)` one instance. -/
theorem sortCompThinLLe (X : B ⟶ A.P) (C S : A.L ⟶ A.L) (T : A.P ⟶ A.P) (hC : C ≤ 𝟙) (hCS : C ≫ S ≤ S ≫ C) :
    X ≫ ((Λ ∋)° ≫ (C ≫ ((Λ ∋ ≫ (T ≫ (Λ ∋)°)) ⊓ S))) ≤ X ≫ (T ≫ ((Λ ∋)° ≫ C)) :=
  calc X ≫ ((Λ ∋)° ≫ (C ≫ ((Λ ∋ ≫ (T ≫ (Λ ∋)°)) ⊓ S))) ≤ X ≫ ((Λ ∋)° ≫ ((C ≫ S) ⊓ (C ≫ (Λ ∋ ≫ (T ≫ (Λ ∋)°))))) :=
        Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl
          (le_inf (Core.Rel.comp_mono le_rfl inf_le_right) (Core.Rel.comp_mono le_rfl inf_le_left)))
    _ ≤ X ≫ ((Λ ∋)° ≫ ((S ≫ C) ⊓ (𝟙 ≫ (Λ ∋ ≫ (T ≫ (Λ ∋)°))))) :=
        Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (inf_le_inf hCS (Core.Rel.comp_mono hC le_rfl)))
    _ = X ≫ ((Λ ∋)° ≫ ((S ≫ C) ⊓ (Λ ∋ ≫ (T ≫ (Λ ∋)°)))) := by rel_step [] rfl
    _ ≤ X ≫ ((Λ ∋)° ≫ ((S ⊓ ((Λ ∋ ≫ (T ≫ (Λ ∋)°)) ≫ C°)) ≫ C)) := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.modular _ _ _))
    _ ≤ X ≫ ((Λ ∋)° ≫ (((Λ ∋ ≫ (T ≫ (Λ ∋)°)) ≫ C°) ≫ C)) := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono inf_le_right le_rfl))
    _ ≤ X ≫ ((Λ ∋)° ≫ (((Λ ∋ ≫ (T ≫ (Λ ∋)°)) ≫ 𝟙°) ≫ C)) :=
        Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (Core.Rel.comp_mono le_rfl (Core.Rel.recip_mono hC)) le_rfl))
    _ = X ≫ (((Λ ∋)° ≫ Λ ∋) ≫ (T ≫ ((Λ ∋)° ≫ C))) := by rel_step [] rfl
    _ ≤ X ≫ (𝟙 ≫ (T ≫ ((Λ ∋)° ≫ C))) := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (lamSimple ∋) le_rfl)
    _ = X ≫ (T ≫ ((Λ ∋)° ≫ C)) := by rel_step [] rfl

-- Forms: `sort(≼) = Λ(∋)° ordered(≼)` (`setify` is `Λ(∋) : [A] ⟶ P(A)`), `min(Q) = elems est(Q)`. The prelude has no
-- `ordered`, `subseq`, `minL`, `thinL`: the two rows state the stronger form, `ordered(≼)` any coreflexive `C`,
-- `subseq` any `S` with `C S ⊑ S C` (freyd's `ordered_comp_subseq_le`), `thin(Q)` inline after `X : β ⟶ P(α)` (A8_1).
-- not ported: bumpFold_eq_singleton_minL (08-thinning.typ:477): `∀`/`∃` over elements, no relation equation
-- not ported: bumpRel_wrap, bumpRel_cons (08-thinning.typ:440): `bump(Q)` is defined by `match` on the host list; stating it means defining `bump` as a fold of cases, and these two are its defining equations
-- not ported: le_thinL_iff (08-thinning.typ:446): an `↔` of two conjunctions-- not ported: bumpFold_le_thinL (08-thinning.typ:449): needs `bump(Q)` and `subseq` defined and the covering proof by list induction (`bumpFold_covers`, `subseqP_of_bumpFold`); no list-level fold proof in rel yet
-- not ported: sort_comp_filter_le (08-thinning.typ:485): needs `filter(p)` as the longest passing subsequence (`inlistP_of_longest`) and `ordered`, `subseq` as definitions
-- not ported: sort_comp_list_le (08-thinning.typ:483): `ordered(g≼g°) L(g) ⊑ L(g) ordered(≼)` is a property of `ordered`'s definition; `ordered` is not in the prelude and `powerRel(g)` does not elaborate (A5_4)
-- not ported: merge_top, prodMap_sort_comp_merge_le (08-thinning.typ:858,488): `merge(≼)` is an inductive host relation on pairs of lists, a recursion on two arguments that a plain fold `⦇e,S⦈` does not state; `P×P` needs `powerRel`
-- not ported: Fmap_sort_comp_cpL_le (ListRel and Poly), Fmap_sort_comp_cpL_list_filter_le, sortedAlg_fusion, thinningList (08-thinning.typ:490,492,127,608,574): `cpL` over a polynomial relator `F` (relator-indexed family), `Alg F`, `InitialAlgebra`; rel has no relator parameter


end Rel.Programs.Aop
