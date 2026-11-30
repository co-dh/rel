import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA2_6
import Rel.Lang.Laws.AopA6_TreeTip
import Rel.Programs.Aop.A5_3

/-! # Tree/tip datatype of B&dM §6 (`AOP/A6_TreeTip.lean`), in Rel

The tree is `T = fix(G)`, `G(X) = N + X×X`: `tip = inl α`, `bin = inr α`. freyd's `cataTreeFold h` is the fold
`fold(h) ≜ ⦇h⦈`; its two computation rules are `α ⦇h⦈ = G(⦇h⦈) h` (`Tm.cata_cancel_den`) read on each summand.
`tips ≜ fold([𝟙, plus])` runs on `bin(bin(tip 3, tip 4), tip 5)`. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.aopA5_3 in
rel_program aopA6_TreeTip where
    obj N = 0…20
    obj G(X) = N + (X×X)
    obj T = fix(G)
    tip : N ⟶ T ≜ inl α(G(T), T)
    bin : T×T ⟶ T ≜ inr α(G(T), T)
    fold(h : G(N) ⟶ N) : T ⟶ N ≜ ⦇h⦈
    -- the fold equation, from which both rules of freyd's `cataTreeFold` follow
    theorem foldAlg(h : G(N) ⟶ N) : α(G(T), T) fold(h) = G(fold(h)) h by Rel.Lang.Tm.cata_cancel_den

    -- cataTreeFold_tip (Freyd.Alg.RelSet.TT.cataTreeFold_tip, 03-applications.typ:170): at a tip, `h` on `inl`
    theorem tipFold(h : G(N) ⟶ N) : tip fold(h) = inl h := calc
      tip fold(h)
        = := ≜ tip
      inl α(G(T), T) fold(h)
        = := foldAlg(h)
      inl G(fold(h)) h
        = := juncComp(𝟙 inl, ⟨π₁ fold(h), π₂ fold(h)⟩ inr, h)
      inl [𝟙 inl h, ⟨π₁ fold(h), π₂ fold(h)⟩ inr h]
        = := u1Junc(𝟙 inl h, ⟨π₁ fold(h), π₂ fold(h)⟩ inr h)
      𝟙 inl h
        = := ≜ tip
      inl h

    -- cataTreeFold_bin (…TT.cataTreeFold_bin, 03-applications.typ:171): at a node, both subtrees folded, then `h`
    theorem binFold(h : G(N) ⟶ N) : bin fold(h) = ⟨π₁ fold(h), π₂ fold(h)⟩ inr h := calc
      bin fold(h)
        = := ≜ bin
      inr α(G(T), T) fold(h)
        = := foldAlg(h)
      inr G(fold(h)) h
        = := juncComp(𝟙 inl, ⟨π₁ fold(h), π₂ fold(h)⟩ inr, h)
      inr [𝟙 inl h, ⟨π₁ fold(h), π₂ fold(h)⟩ inr h]
        = := u2Junc(𝟙 inl h, ⟨π₁ fold(h), π₂ fold(h)⟩ inr h)
      ⟨π₁ fold(h), π₂ fold(h)⟩ inr h

    tips : T ⟶ N ≜ fold([𝟙, plus])
    l3 : 1 ⟶ T ≜ {(∗,3)} tip
    l4 : 1 ⟶ T ≜ {(∗,4)} tip
    l5 : 1 ⟶ T ≜ {(∗,5)} tip
    two : 1 ⟶ T ≜ ⟨⟨l3, l4⟩ bin, l5⟩ bin
    test two tips = {(∗,12)}

-- not ported yet: the relator laws of `G` (`G(𝟙) = 𝟙`, `G(R) G(S) = G(R S)`, `G(R)° = G(R°)`, `G(R ∩ S) ⊑ G(R) ∩ G(S)`):
-- proved generic in the functor as `Rel.Lang.Tm.gmap*_den`, but `G(R)` elaborates to the unfolded term, so a lemma
-- generic in `F` cannot be unified with the statement (FIXF-R4 handoff)

end Rel.Programs
