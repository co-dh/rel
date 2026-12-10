import Rel.Programs.Prelude
import Rel.Programs.Aop.A5_3
import Rel.Programs.Aop.A5_5_Leaf
import Rel.Programs.Aop.S2_30
import Rel.Lang.Laws.AopS2_30
import Rel.Lang.Laws.AopA6_3

/-! # Hylomorphisms of freyd §6.3 (`AOP/A6_3.lean`), in Rel

At the list datatype `α = [nil, snoc]` the algebras are `T = [e, S]` and `h = [e', S']`, `⦇T⦈` is the prelude's `⦇e, S⦈`,
`H = ⦇T⦈°⦇h⦈`, and the body `T° F(X) h` is `e°e' ∪ (S°(X×𝟙)S')`. Each row holds for every pair of algebras on the list. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopA5_3 Rel.Programs.aopA5_5_Leaf Rel.Programs.aopS2_30 in
rel_program aopA6_3 where
    -- Freyd.Alg.hylo_fixed, 06-recursive.typ:120, 09-dynamic.typ:88
    theorem relCataAlpha : ⦇nil, snoc⦈ = 𝟙 by Rel.Lang.Tm.fold_nil_snoc_den  -- Freyd.Alg.relCata_alpha, 02-categories.typ:84
    lean theorem hyloFixed' {A B C : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod B A).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (S' : _root_.Rel (Obj.prod C A).El C.El) :
        e° ≫ e' ⊔ S° ≫ Core.Rel.rprodMap ((Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S)° ≫ Rel.Lang.foldDen (𝟙 _ ⊓ e'° ≫ e') S') (𝟙 _) ≫ S' =
          (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S)° ≫ Rel.Lang.foldDen (𝟙 _ ⊓ e'° ≫ e') S' :=
      Rel.Lang.hylo_fold_fix e S e' S'
    lean theorem hyloLeOfPrefixed' {A B C : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod B A).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (S' : _root_.Rel (Obj.prod C A).El C.El) (X : _root_.Rel B.El C.El)
        (h : e° ≫ e' ⊔ S° ≫ Core.Rel.rprodMap X (𝟙 _) ≫ S' ≤ X) :
        (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S)° ≫ Rel.Lang.foldDen (𝟙 _ ⊓ e'° ≫ e') S' ≤ X :=
      Rel.Lang.hylo_fold_le e S e' S' X h

-- not ported: hylo_body_coprod (Freyd.Alg.hylo_body_coprod, 06-recursive.typ:135): element quantifier ∀/∃ in the statement
-- not ported: hylo_eq_mu (Freyd.Alg.hylo_eq_mu, 06-recursive.typ:123): `μ` of a Lean function `fun X => S° ≫ F(X) ≫ R`, which the language does not state; its two halves are `hyloFixed` and `hyloLeOfPrefixed`
-- not ported: hylo_eq_mu_coprod (Freyd.Alg.hylo_eq_mu_coprod, 06-recursive.typ:137): element quantifier ∀/∃ in the statement
end Rel.Programs
