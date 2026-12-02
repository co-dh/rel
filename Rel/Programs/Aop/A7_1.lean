import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA7_1

/-! # Laws of AOP `A7_1.lean` (companion `07-optimisation.typ`), in Rel

Each theorem is named after its freyd declaration's last component, with the declaration and the companion position
(chapter file : line) beside it. `τ` is freyd's `singletonMap`; `Λ(S)` has a sorted list at every point where the
premise `dom(Λ(S)) = 𝟙` holds. -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program aopA7_1 where
    theorem singletonMapCompLb(R : A ⟶ A) : τ elems (∋°\R) = R by Rel.Lang.Tm.singletonMapCompLb_den  -- Freyd.Alg.singletonMap_comp_lb, 07-optimisation.typ:61
    theorem lamCompLb(S : B ⟶ A, R : A ⟶ C) if dom(Λ(S) elems) = 𝟙 then Λ(S) elems (∋°\R) = S°\R by Rel.Lang.Tm.lamCompLb_den  -- Freyd.Alg.Λ_comp_lb, 07-optimisation.typ:81
    theorem memLeftDivEq(Z : A ⟶ C) if dom(Λ(Z°) elems) = 𝟙 then ∋°\Z = (∋°\∋°) (Λ(Z°) elems)° by Rel.Lang.Tm.memLeftDivEq_den  -- Freyd.Alg.mem_leftDiv_eq, 00-laws.typ:453

    theorem lamCompEst(S : B ⟶ A, Q : A ⟶ A) if dom(Λ(S) elems) = 𝟙 then Λ(S) elems est(Q) = S ∩ (S°\(Q° ∪ ran(S))) by Rel.Lang.Tm.lamCompEst_den  -- Freyd.Alg.Λ_comp_est, 07-optimisation.typ:29
    theorem lamCompEstContext(S : B ⟶ A, Q : A ⟶ A) if dom(Λ(S) elems) = 𝟙 then Λ(S) elems est((Q ∪ 𝟙) ∩ (S°S)) = Λ(S) elems est(Q) by Rel.Lang.Tm.lamCompEstContext_den  -- Freyd.Alg.Λ_comp_est_context, 07-optimisation.typ:30
    theorem singletonMapCompEst(Q : A ⟶ A) : τ elems est(Q) = 𝟙 ∩ (Q ∪ 𝟙)° by Rel.Lang.Tm.singletonMapCompEst_den  -- Freyd.Alg.singletonMap_comp_est, 07-optimisation.typ:27
    theorem powerRelMapCompEst(f : A ⟶ B, Q : B ⟶ B) if dom(f) = 𝟙, f°f ⊑ 𝟙, dom(Λ(∋ f) elems) = 𝟙 then Λ(∋ f) elems est(Q) = est(f (Q ∪ 𝟙) f°) f by Rel.Lang.Tm.powerRelMapCompEst_den  -- Freyd.Alg.powerRel_map_comp_est, 07-optimisation.typ:33 (`P(f) = E(f)` for a map `f`, `powerRel_map`)
    theorem bigUnionCompLb(R : A ⟶ A, X : [[A]] ⟶ A) if X = ∋ ∋, dom(Λ(X) elems) = 𝟙 then Λ(X) elems (∋°\R) = ∋°\(∋°\R) by Rel.Lang.Tm.bigUnionCompLb_den  -- Freyd.Alg.bigUnion_comp_lb, 07-optimisation.typ:81 (`union = Λ(X)` with `X = ∋ ∋`; a premise `∋ ∋` would be typed at its own object, so `X` carries the type)

-- not ported: powerRel_comp_est_le (Freyd.Alg.powerRel_comp_est_le, 07-optimisation.typ:196), powerRel_est_eq_bigUnion (07-optimisation.typ:39, 10-appendix.typ:85), powerRel_est_le_bigUnion (07-optimisation.typ:212): `powerRel` has no closed Rel term (A5_4: `∋°` under `\` needs keys where none are supplied), and the last two also need `union`, which has no prelude row

end Rel.Programs
