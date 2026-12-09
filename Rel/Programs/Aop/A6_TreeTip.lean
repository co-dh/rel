import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA2_6
import Rel.Lang.Laws.AopA6_TreeTip
import Rel.Programs.Aop.A5_3

/-! # Tree/tip datatype of B&dM §6 (`AOP/A6_TreeTip.lean`), in Rel

The tree is `T = μ(G)`, `G(X) = N + X×X`: `tip = inl α`, `bin = inr α`. freyd's `cataTreeFold h` is the fold
`fold(h) ≜ ⦇h⦈`; its two computation rules are `α ⦇h⦈ = G(⦇h⦈) h` (`Tm.cata_cancel_den`) read on each summand.
`tips ≜ fold([𝟙, plus])` runs on `bin(bin(tip 3, tip 4), tip 5)`. `G`'s relator laws cite the lemmas generic in
the functor at `G`, `by Rel.Lang.Tm.gmapId_den(G)`. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopA5_3 in
rel_program aopA6_TreeTip where
    obj N = 0…20
    obj G(X) = N + (X×X)
    obj T = μ(G)
    tip : N ⟶ T ≜ inl α(G(T), T)
    bin : T×T ⟶ T ≜ inr α(G(T), T)
    fold(h : G(N) ⟶ N) : T ⟶ N ≜ ⦇h⦈
    -- the fold equation, from which both rules of freyd's `cataTreeFold` follow
    theorem foldAlg(h : G(N) ⟶ N) : α(G(T), T) fold(h) = G(fold(h)) h by Rel.Lang.Tm.cata_cancel_den
    -- `G(X) = [inl, ⟨π₁ X, π₂ X⟩ inr]`
    lean theorem foldAlg' (h : _root_.Rel (Int64 ⊕ Int64 × Int64) Int64) :
        Rel.Lang.PF.alphaDen _ ≫ aopA6_TreeTip.fold.rel h =
          Core.Rel.junc Core.Rel.inl (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ aopA6_TreeTip.fold.rel h)
            (Core.Rel.graph Prod.snd ≫ aopA6_TreeTip.fold.rel h) ≫ Core.Rel.inr) ≫ h := by
      delta aopA6_TreeTip.fold.rel; exact Rel.Lang.PF.alphaDen_mu _ fun _ _ h => by gcongr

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
    -- `tipFold` has no `lean` row: `tip.rel` starts with `N = 0…20`'s guard, a literal table no Lean name spells
    lean theorem binFold' (h : _root_.Rel (Int64 ⊕ Int64 × Int64) Int64) :
        aopA6_TreeTip.bin.rel ≫ aopA6_TreeTip.fold.rel h =
          Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ aopA6_TreeTip.fold.rel h)
            (Core.Rel.graph Prod.snd ≫ aopA6_TreeTip.fold.rel h) ≫ Core.Rel.inr ≫ h := by
      show (Core.Rel.inr ≫ _) ≫ _ = _
      rw [Relation.comp_assoc, aopA6_TreeTip.foldAlg', ← Relation.comp_assoc, Core.Rel.inr_junc, Relation.comp_assoc]

    tips : T ⟶ N ≜ fold([𝟙, plus])
    l3 : 1 ⟶ T ≜ {(∗,3)} tip
    l4 : 1 ⟶ T ≜ {(∗,4)} tip
    l5 : 1 ⟶ T ≜ {(∗,5)} tip
    two : 1 ⟶ T ≜ ⟨⟨l3, l4⟩ bin, l5⟩ bin
    test two tips = {(∗,12)}

    -- the relator laws of `G` (B&dM 5.1), each a lemma generic in the functor cited at `G`
    theorem gmapId : G(𝟙) = 𝟙 by Rel.Lang.Tm.gmapId_den(G)
    theorem gmapComp(R : A ⟶ B, S : B ⟶ C) : G(R) G(S) = G(R S) by Rel.Lang.Tm.gmapComp_den(G)
    -- `G(R)°` is the converse pushed to the leaves (`convTm`), which `gmapConv_den` states as `PF.mapConv`
    theorem gmapConv(R : A ⟶ B) : G(R)° = G(R°) by Rel.Lang.Tm.gmapConv_den(G)    theorem gmapMeet(R : A ⟶ B, S : A ⟶ B) : G(R ∩ S) ⊑ G(R) ∩ G(S) by Rel.Lang.Tm.gmapMeet_den(G)
    -- `𝟙` lax natural from `G` to itself, the theorem `idGLax(R : α ⟶ β) : G(R) idG ⊑ idG G(R)`
    idG : G(A) ⟶ G(A) ≜ 𝟙
    idG : G ⇝ G by Rel.Lang.Tm.gmapIdLax_den(G)
    -- the same laws on `G(R) = [inl, ⟨π₁ R, π₂ R⟩ inr]` as a `.rel` spells it, pointwise on the two summands
    lean theorem gmapId' {A : Obj} :
        Core.Rel.junc (Core.Rel.inl (α := Int64))
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 A.El) (Core.Rel.graph Prod.snd ≫ 𝟙 A.El) ≫
          Core.Rel.inr) = 𝟙 (Int64 ⊕ A.El × A.El) :=
      Core.Rel.ext fun u v => by
        rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;>
          simp [Core.Rel.junc, Core.Rel.rpair, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, flip, eq_comm]
    lean theorem gmapComp' {A B C : Obj} (R : _root_.Rel A.El B.El) (S : _root_.Rel B.El C.El) :
        Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R) ≫
            Core.Rel.inr) ≫
          Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ S) (Core.Rel.graph Prod.snd ≫ S) ≫
            Core.Rel.inr) =
        Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R ≫ S)
          (Core.Rel.graph Prod.snd ≫ R ≫ S) ≫ Core.Rel.inr) :=
      Core.Rel.ext fun u v => by
        rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;>
          simp [Core.Rel.junc, Core.Rel.rpair, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, flip,
            Sum.exists, Prod.exists] <;> aesop
    lean theorem gmapConv' {A B : Obj} (R : _root_.Rel A.El B.El) :
        (Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R) ≫
          Core.Rel.inr))° =
        Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R°) (Core.Rel.graph Prod.snd ≫ R°) ≫
          Core.Rel.inr) :=
      Core.Rel.ext fun u v => by
        rcases u with _ | ⟨_, _⟩ <;> rcases v with _ | ⟨_, _⟩ <;>
          simp [Core.Rel.junc, Core.Rel.rpair, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, Relation.Comp, flip]
            <;> aesop
    lean theorem gmapMeet' {A B : Obj} (R S : _root_.Rel A.El B.El) :
        Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ (R ⊓ S))
            (Core.Rel.graph Prod.snd ≫ (R ⊓ S)) ≫ Core.Rel.inr) ≤
          Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R) ≫
            Core.Rel.inr) ⊓
          Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ S) (Core.Rel.graph Prod.snd ≫ S) ≫
            Core.Rel.inr) :=
      le_inf (by gcongr <;> exact inf_le_left) (by gcongr <;> exact inf_le_right)
    lean theorem idGLax' {A B : Obj} (R : _root_.Rel A.El B.El) :
        Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R) ≫
            Core.Rel.inr) ≫ aopA6_TreeTip.idG.rel ≤
          aopA6_TreeTip.idG.rel ≫ Core.Rel.junc (Core.Rel.inl (α := Int64))
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R) ≫ Core.Rel.inr) := by
      delta aopA6_TreeTip.idG.rel; rw [Relation.comp_eq, Relation.eq_comp]

end Rel.Programs
