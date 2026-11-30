import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA2_6
import Rel.Lang.Laws.AopA6_TreeTip
import Rel.Programs.Aop.A5_3

/-! # Tree/tip datatype of B&dM §6 (`AOP/A6_TreeTip.lean`), in Rel

The tree is `T = fix(G)`, `G(X) = N + X×X`: `tip = inl α`, `bin = inr α`. freyd's `cataTreeFold h` is the fold
`fold(h) ≜ ⦇h⦈`; its two computation rules are `α ⦇h⦈ = G(⦇h⦈) h` (`Tm.cata_cancel_den`) read on each summand.
`tips ≜ fold([𝟙, plus])` runs on `bin(bin(tip 3, tip 4), tip 5)`. `G`'s relator laws cite the lemmas generic in
the functor at `G`, `by Rel.Lang.Tm.gmapId_den(G)`. -/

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

    -- the relator laws of `G` (B&dM 5.1), each a lemma generic in the functor cited at `G`
    theorem gmapId : G(𝟙) = 𝟙 by Rel.Lang.Tm.gmapId_den(G)
    theorem gmapComp(R : α ⟶ β, S : β ⟶ γ) : G(R) G(S) = G(R S) by Rel.Lang.Tm.gmapComp_den(G)
    -- not citable yet: the program's `G(R)°` is `convTm` of `G(R)` (the converse pushed to the leaves), not
    -- `Tm.conv`, so `gmapConv_den(G)` states another term (FIXF-R4 handoff-cite)
    -- theorem gmapConv(R : α ⟶ β) : G(R)° = G(R°) by Rel.Lang.Tm.gmapConv_den(G)
    theorem gmapMeet(R : α ⟶ β, S : α ⟶ β) : G(R ∩ S) ⊑ G(R) ∩ G(S) by Rel.Lang.Tm.gmapMeet_den(G)
    -- `𝟙` lax natural from `G` to itself, the theorem `idGLax(R : α ⟶ β) : G(R) idG ⊑ idG G(R)`
    idG : G(α) ⟶ G(α) ≜ 𝟙
    idG : G ⇝ G by Rel.Lang.Tm.gmapIdLax_den(G)

end Rel.Programs
