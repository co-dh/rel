import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA10_1

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program aopA10_1 where
    -- Freyd.Alg.greedy_dp_lower, 10-greedy.typ:39. Stronger form: `H : α ⟶ β` replaces `⦇h⦈ ⦇T⦈°` (the list relator `F(R)` for freyd's `F`, `T : [α] ⟶ α`), with only `T° F(H) h ⊑ H`; `est(R)` is freyd's `est(R ∪ 𝟙)`
    theorem greedyDpLower(T : [A] ⟶ A, h : [B] ⟶ B, H : A ⟶ B, Q : [A] ⟶ [A], R : B ⟶ B) if T° L(H) h ⊑ H then Λ(T°) elems est(Q) L(Λ(H) elems est(R)) h ⊑ H by Rel.Lang.Tm.greedyDpLower_den
    -- Freyd.Alg.greedy_dp_upper, 10-greedy.typ:40. Stronger form: `H ⊑ T° F(H) h` for any `H`, `h` simple (freyd: a map), and freyd's `≤`, `Q` are `R ∪ 𝟙`, `Q ∪ 𝟙` (the prelude's `est`); the goal is freyd's `≤°` = `R° ∪ 𝟙`
    theorem greedyDpUpper(T : [A] ⟶ A, h : [B] ⟶ B, H : A ⟶ B, Q : [A] ⟶ [A], R : B ⟶ B) if H ⊑ T° L(H) h, h° h ⊑ 𝟙, L(R ∪ 𝟙) h ⊑ h (R ∪ 𝟙), (R ∪ 𝟙)(R ∪ 𝟙) ⊑ R ∪ 𝟙, (Q ∪ 𝟙) L(H) h ⊑ L(H) h (R ∪ 𝟙) then H° Λ(T°) elems est(Q) L(Λ(H) elems est(R)) h ⊑ R° ∪ 𝟙 by Rel.Lang.Tm.greedyDpUpper_den
    -- Freyd.Alg.RelSet.greedy_disjoint_ranges, 10-greedy.typ:47; `Q₁ + Q₂` is `[Q₁ inl, Q₂ inr]`, `[V₁,V₂]°` elaborates to `V₁° inl ∪ V₂° inr`
    theorem greedyDisjointRanges(V₁ : A ⟶ C, V₂ : B ⟶ C, U₁ : A ⟶ D, U₂ : B ⟶ D, Q₁ : A ⟶ A, Q₂ : B ⟶ B) if V₂ V₁° = 𝟘 then Λ([V₁, V₂]°) elems est([Q₁ inl, Q₂ inr]) [U₁, U₂] = (ran(V₁) Λ(V₁°) elems est(Q₁) U₁) ∪ (ran(V₂) Λ(V₂°) elems est(Q₂) U₂) by Rel.Lang.Tm.greedyDisjointRanges_den


-- not ported: greedy_dp, greedy_dp_prefixed, greedy_dp_step1 (Freyd.Alg, 10-greedy.typ:16): `mu (fun X : A ⟶ B => Λ(T°) est(Q) F.map X h)` and `M T h ≤` need the initial algebra of a base functor (`⦇T⦈`, `⦇h⦈`, `hylo_fixed`), not the list relator, and `mu` over a Lean function; the two halves greedyDpLower, greedyDpUpper above are the content
-- not ported: greedy_dp_of_birelator (Freyd.Alg, 10-greedy.typ): over a variable `BiRelator G`; no relator parameter exists
-- not ported: est_le_eps, powerRel_inl_est, powerRel_inr_est, est_ran_split, union_le, union_mono (Freyd.Alg, 10-greedy.typ): `est_le_eps` is `estP_iff`'s first conjunct (inlined in greedyDpLower_core); `powerRel` has no closed Rel term (A5_4); `est_ran_split` is the left-to-right half of greedyDisjointRanges' proof; `union_le`/`union_mono` are `RelSet` lattice facts
-- not ported: greedy_dp_arms (Freyd.Alg.RelSet.SL, 10-greedy.typ): the snoc-list functor `F L E` with `arm₁`, `arm₂`, `armQ₁`, `armQ₂` and `rprodMap`, and `mu` over `Λ(…) est(…)` of the model objects

end Rel.Programs
