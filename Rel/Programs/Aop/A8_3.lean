import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA8_3

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA8_3 where
    theorem sortCompMinLLe(C : [A] ⟶ [A], Q : A ⟶ A) if C ⊑ 𝟙 then Λ(∋)° C Λ(∋) elems est(Q) ⊑ elems est(Q) by Rel.Lang.Tm.sortCompMinLLe_den
    theorem sortCompThinLLe(X : B ⟶ P(A),C : [A] ⟶ [A], S : [A] ⟶ [A], Q : A ⟶ A) if C ⊑ 𝟙, C S ⊑ S C then X Λ(∋)° C ((Λ(∋) ((∋° \ ∋°)° ∩ (∋° \ (Q° ∋°))) Λ(∋)°) ∩ S) ⊑ X ((∋° \ ∋°)° ∩ (∋° \ (Q° ∋°))) Λ(∋)° C by Rel.Lang.Tm.sortCompThinLLe_den
    -- `Λ(∋) : [A] ⟶ P(A)` is the list-level `Λ(∋)` then `elems°`; `E` any (`elems est(Q)` fused), `T` any (`thin(Q)`)
    lean theorem sortCompMinLLe' {A : Obj} (C : _root_.Rel (List A.El) (List A.El)) (E : _root_.Rel (List A.El) A.El)
        (hC : C ≤ 𝟙 _) :
        (Rel.Lang.lamDen (A := A.arr) (B := A) Rel.Lang.memDen ≫ (Rel.Lang.elemsDen (B := A))°)° ≫ C ≫
            Rel.Lang.lamDen (A := A.arr) (B := A) Rel.Lang.memDen ≫ E ≤ Rel.Lang.elemsDen (B := A) ≫ E := by
      rintro s b ⟨xs, ⟨g, hL, rfl⟩, ys, hc, zs, hL', hE⟩
      obtain rfl : xs = ys := hC xs ys hc
      obtain rfl := Rel.Lang.lamDen_unique _ hL hL'
      exact ⟨_, rfl, hE⟩
    lean theorem sortCompThinLLe' {B A : Obj} (X : _root_.Rel B.El (Obj.set A).El) (C S : _root_.Rel (List A.El) (List A.El))
        (T : _root_.Rel (Obj.set A).El (Obj.set A).El) (hC : C ≤ 𝟙 _) (hCS : C ≫ S ≤ S ≫ C) :
        X ≫ (Rel.Lang.lamDen (A := A.arr) (B := A) Rel.Lang.memDen ≫ (Rel.Lang.elemsDen (B := A))°)° ≫ C ≫
            (((Rel.Lang.lamDen (A := A.arr) (B := A) Rel.Lang.memDen ≫ (Rel.Lang.elemsDen (B := A))°) ≫ T ≫
              (Rel.Lang.lamDen (A := A.arr) (B := A) Rel.Lang.memDen ≫ (Rel.Lang.elemsDen (B := A))°)°) ⊓ S) ≤
          X ≫ T ≫ (Rel.Lang.lamDen (A := A.arr) (B := A) Rel.Lang.memDen ≫ (Rel.Lang.elemsDen (B := A))°)° ≫ C := by
      rintro x z ⟨w0, hx, v, ⟨g, hL, rfl⟩, w, hc, ⟨t', ⟨g', hL', rfl⟩, t, hT, g'', hL'', rfl⟩, hS⟩
      obtain rfl : v = w := hC v w hc
      obtain rfl : w0 = t' := Subtype.ext (Rel.Lang.lamDen_unique _ hL hL')
      obtain ⟨z', hSz, hCz⟩ := hCS v z ⟨v, hc, hS⟩
      obtain rfl : z' = z := hC z' z hCz
      exact ⟨w0, hx, t, hT, z', ⟨_, hL'', rfl⟩, hCz⟩

-- Forms: `sort(≼) = Λ(∋)° ordered(≼)` (`setify` is `Λ(∋) : [A] ⟶ P(A)`), `min(Q) = elems est(Q)`. The prelude has no
-- `ordered`, `subseq`, `minL`, `thinL`: the two ported rows state the stronger form, `ordered(≼)` any coreflexive `C`,
-- `subseq` any `S` with `C S ⊑ S C` (freyd's `ordered_comp_subseq_le`), `thin(Q)` inline after `X : β ⟶ P(α)` (A8_1).
-- not ported: bumpFold_eq_singleton_minL (08-thinning.typ:477): `∀`/`∃` over elements, no relation equation
-- not ported: bumpRel_wrap, bumpRel_cons (08-thinning.typ:440): `bump(Q)` is defined by `match` on the host list; stating it means defining `bump` as a fold of cases, and these two are its defining equations
-- not ported: le_thinL_iff (08-thinning.typ:446): an `↔` of two conjunctions-- not ported: bumpFold_le_thinL (08-thinning.typ:449): needs `bump(Q)` and `subseq` defined and the covering proof by list induction (`bumpFold_covers`, `subseqP_of_bumpFold`); no list-level fold proof in rel yet
-- not ported: sort_comp_filter_le (08-thinning.typ:485): needs `filter(p)` as the longest passing subsequence (`inlistP_of_longest`) and `ordered`, `subseq` as definitions
-- not ported: sort_comp_list_le (08-thinning.typ:483): `ordered(g≼g°) L(g) ⊑ L(g) ordered(≼)` is a property of `ordered`'s definition; `ordered` is not in the prelude and `powerRel(g)` does not elaborate (A5_4)
-- not ported: merge_top, prodMap_sort_comp_merge_le (08-thinning.typ:858,488): `merge(≼)` is an inductive host relation on pairs of lists, a recursion on two arguments that a plain fold `⦇e,S⦈` does not state; `P×P` needs `powerRel`
-- not ported: Fmap_sort_comp_cpL_le (ListRel and Poly), Fmap_sort_comp_cpL_list_filter_le, sortedAlg_fusion, thinningList (08-thinning.typ:490,492,127,608,574): `cpL` over a polynomial relator `F` (relator-indexed family), `Alg F`, `InitialAlgebra`; rel has no relator parameter

end Rel.Programs
