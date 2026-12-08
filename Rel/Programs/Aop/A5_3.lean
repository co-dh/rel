import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_3

/-! # Sum laws of B&dM §5.3 (`AOP/A5_3.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. `[R,S]` is `inl°R ∪ inr°S`, `R ⊕ S` is `[R inl, S inr]` (prelude `_⊕_`);
`C.u₁`, `C.u₂` are `inl`, `inr` (`Rel/Lang/Laws/AopA5_3.lean`). -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program aopA5_3 where
    theorem juncComp(R : A ⟶ C, S : B ⟶ C, Z : C ⟶ D) : [R, S] Z = [R Z, S Z] by Rel.Lang.Tm.junc_comp_den  -- Freyd.Alg.junc_comp, 05-datatypes.typ:166 and 07-optimisation.typ:822
    theorem u1Junc(R : A ⟶ C, S : B ⟶ C) : inl [R, S] = R by Rel.Lang.Tm.u1_junc_den  -- Freyd.Alg.u₁_junc, 05-datatypes.typ:159
    theorem u2Junc(R : A ⟶ C, S : B ⟶ C) : inr [R, S] = S by Rel.Lang.Tm.u2_junc_den  -- Freyd.Alg.u₂_junc, 05-datatypes.typ:159
    theorem juncUnique(R : A ⟶ C, S : B ⟶ C, T : A+B ⟶ C) if inl T = R, inr T = S then T = [R, S] by Rel.Lang.Tm.junc_unique_den  -- Freyd.Alg.junc_unique, 05-datatypes.typ:159
    theorem juncRecipJunc(U : A ⟶ D, V : B ⟶ D, R : A ⟶ C, S : B ⟶ C) : [U, V]° [R, S] = (U° R) ∪ (V° S) by Rel.Lang.Tm.junc_recip_junc_den  -- Freyd.Alg.junc_recip_junc, 05-datatypes.typ:165
    theorem lamJunc(R : A ⟶ C, S : B ⟶ C) : Λ([R, S]) = [Λ(R), Λ(S)] by Rel.Lang.Tm.Λ_junc_den  -- Freyd.Alg.Λ_junc, 05-datatypes.typ:219
    -- `R = Λ(R)∋` needs an array of images at every point, so the premises are `dom(Λ(R)) = 𝟙`, `dom(Λ(S)) = 𝟙`
    -- Freyd.Alg.junc_eq_Λ_junc_eps, 05-datatypes.typ:157
    theorem juncEqLamJuncEps(R : A ⟶ C, S : B ⟶ C) if dom(Λ(R)) = 𝟙, dom(Λ(S)) = 𝟙 then [R, S] = [Λ(R), Λ(S)] ∋ := calc
      [R, S]
        = := lamEps(R)
      [Λ(R) ∋, S]
        = := lamEps(S)
      [Λ(R) ∋, Λ(S) ∋]
        = := juncComp(Λ(R), Λ(S), ∋)
      [Λ(R), Λ(S)] ∋
    -- Freyd.Alg.u_junc_Λ_eps (first conjunct), 05-datatypes.typ:222
    theorem u1JuncLamEps(R : A ⟶ C, S : B ⟶ C) if dom(Λ(R)) = 𝟙 then inl [Λ(R), Λ(S)] ∋ = R := calc
      inl [Λ(R), Λ(S)] ∋
        = := u1Junc(Λ(R), Λ(S))
      Λ(R) ∋
        = := lamEps(R)
      R
    -- Freyd.Alg.u_junc_Λ_eps (second conjunct), 05-datatypes.typ:222
    theorem u2JuncLamEps(R : A ⟶ C, S : B ⟶ C) if dom(Λ(S)) = 𝟙 then inr [Λ(R), Λ(S)] ∋ = S := calc
      inr [Λ(R), Λ(S)] ∋
        = := u2Junc(Λ(R), Λ(S))
      Λ(S) ∋
        = := lamEps(S)
      S
    theorem sumMapInterJuncRecip(R : A ⟶ B, S : A' ⟶ B', P : A ⟶ C, Q : A' ⟶ C, U : B ⟶ C, V : B' ⟶ C) : [R inl, S inr] ∩ ([P, Q] [U, V]°) = [(R ∩ (P U°)) inl, (S ∩ (Q V°)) inr] by Rel.Lang.Tm.sumMap_inter_junc_recip_den  -- Freyd.Alg.sumMap_inter_junc_recip, 05-datatypes.typ:246

end Rel.Programs
