import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA6_2

/-! # Fixed-point laws of freyd §6.2 (`AOP/A6_2.lean`), in Rel

freyd's `relCata R` over its initial algebra is, at the list datatype `α = [nil, snoc]`, the prelude's left fold `⦇e, S⦈`,
and its recursion body `α° ≫ F(X) ≫ R` is `nil°e ∪ (snoc°(X×𝟙)S)` (as `foldCancel` in `A5_5`). The algebra `R = [e, S]`
and `T = [e', g]` are stated by their seeds and steps, so each row holds for every pair of algebras on the list datatype
(`F(S) T = [e', (S×𝟙) g]` after `S`). -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA6_2 where
    theorem relCataLeOfPrefixed(e : 1 ⟶ B, S : B×A ⟶ B, X : [A] ⟶ B) if nil°e ∪ (snoc°(X×𝟙)S) ⊑ X then ⦇e, S⦈ ⊑ X by Rel.Lang.Tm.relCata_le_of_prefixed_den  -- Freyd.Alg.relCata_le_of_prefixed, 06-recursive.typ:68
    theorem leRelCataOfPostfixed(e : 1 ⟶ B, S : B×A ⟶ B, X : [A] ⟶ B) if X ⊑ nil°e ∪ (snoc°(X×𝟙)S) then X ⊑ ⦇e, S⦈ by Rel.Lang.Tm.le_relCata_of_postfixed_den  -- Freyd.Alg.le_relCata_of_postfixed, 06-recursive.typ:71
    theorem relCataCompPrefixed(e : 1 ⟶ B, f : B×A ⟶ B, e' : 1 ⟶ C, g : C×A ⟶ C, S : B ⟶ C) if e' ⊑ e S, (S×𝟙) g ⊑ f S then nil°e' ∪ (snoc°((⦇e, f⦈ S)×𝟙)g) ⊑ ⦇e, f⦈ S by Rel.Lang.Tm.relCata_comp_prefixed_den  -- Freyd.Alg.relCata_comp_prefixed, 06-recursive.typ:90
    -- Freyd.Alg.relCata_le_comp, 06-recursive.typ:81: `relCataCompPrefixed` is the premise of `relCataLeOfPrefixed`
    lean theorem relCataLeComp' {B A C : Obj} (R0 : _root_.Rel PUnit.{1} B.El) (R1 : _root_.Rel (B.El × A.El) B.El) (R2 : _root_.Rel PUnit.{1} C.El) (R3 : _root_.Rel (C.El × A.El) C.El) (R4 : _root_.Rel B.El C.El) (h1 : R2 ≤ R0 ≫ R4) (h2 : Core.Rel.rprodMap R4 Eq ≫ R3 ≤ R1 ≫ R4) : LE.le (α := _root_.Rel (List A.El) C.El) (@Lang.foldDen A C (Eq ⊓ R2° ≫ R2) R3) (@Lang.foldDen A B (Eq ⊓ R0° ≫ R0) R1 ≫ R4) := calc
        (@Lang.foldDen A C (Eq ⊓ R2° ≫ R2) R3 : _root_.Rel (List A.El) C.El)
        _ ≤ (@Lang.foldDen A B (Eq ⊓ R0° ≫ R0) R1 ≫ R4 : _root_.Rel (List A.El) C.El) := by rel_step [ran] (relCataLeOfPrefixed.rel (B := C) (A := A) R2 R3 (@Lang.foldDen A B (Eq ⊓ R0° ≫ R0) R1 ≫ R4) (by rel_step [ran] (relCataCompPrefixed.rel (B := B) (A := A) (C := C) R0 R1 R2 R3 R4 (by rel_step [] h1) (by rel_step [] h2))))
    theorem relCataCompPostfixed(e : 1 ⟶ B, f : B×A ⟶ B, e' : 1 ⟶ C, g : C×A ⟶ C, S : B ⟶ C) if e S ⊑ e', f S ⊑ (S×𝟙) g then (⦇e, f⦈ S) ⊑ nil°e' ∪ (snoc°((⦇e, f⦈ S)×𝟙)g) by Rel.Lang.Tm.relCata_comp_postfixed_den  -- Freyd.Alg.relCata_comp_postfixed, 06-recursive.typ:100
    -- Freyd.Alg.comp_le_relCata, 06-recursive.typ:82: `relCataCompPostfixed` is the premise of `leRelCataOfPostfixed`
    lean theorem compLeRelCata' {B A C : Obj} (R0 : _root_.Rel PUnit.{1} B.El) (R1 : _root_.Rel (B.El × A.El) B.El) (R2 : _root_.Rel PUnit.{1} C.El) (R3 : _root_.Rel (C.El × A.El) C.El) (R4 : _root_.Rel B.El C.El) (h1 : R0 ≫ R4 ≤ R2) (h2 : R1 ≫ R4 ≤ Core.Rel.rprodMap R4 Eq ≫ R3) : LE.le (α := _root_.Rel (List A.El) C.El) (@Lang.foldDen A B (Eq ⊓ R0° ≫ R0) R1 ≫ R4) (@Lang.foldDen A C (Eq ⊓ R2° ≫ R2) R3) := calc
        (@Lang.foldDen A B (Eq ⊓ R0° ≫ R0) R1 ≫ R4 : _root_.Rel (List A.El) C.El)
        _ ≤ (@Lang.foldDen A C (Eq ⊓ R2° ≫ R2) R3 : _root_.Rel (List A.El) C.El) := by rel_step [ran] (leRelCataOfPostfixed.rel (B := C) (A := A) R2 R3 (@Lang.foldDen A B (Eq ⊓ R0° ≫ R0) R1 ≫ R4) (by rel_step [ran] (relCataCompPostfixed.rel (B := B) (A := A) (C := C) R0 R1 R2 R3 R4 (by rel_step [] h1) (by rel_step [] h2))))
    lean theorem relCataLeOfPrefixed' {A B : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (B.prod A).El B.El)
        (X : _root_.Rel A.arr.El B.El)
        (h : Rel.Lang.nilDen° ≫ e ⊔ (Core.Rel.graph fun p : List A.El × A.El => p.1 ++ [p.2])° ≫ Core.Rel.rprodMap X (𝟙 _) ≫ S ≤ X) :
        Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S ≤ X :=
      Rel.Lang.foldDen_le_of_prefixed (by rwa [Rel.Lang.foldStep_ran])
    lean theorem leRelCataOfPostfixed' {A B : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (B.prod A).El B.El)
        (X : _root_.Rel A.arr.El B.El)
        (h : X ≤ Rel.Lang.nilDen° ≫ e ⊔ (Core.Rel.graph fun p : List A.El × A.El => p.1 ++ [p.2])° ≫ Core.Rel.rprodMap X (𝟙 _) ≫ S) :
        X ≤ Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) S :=
      Rel.Lang.le_foldDen_of_postfixed (by rwa [Rel.Lang.foldStep_ran])
    lean theorem relCataCompPrefixed' {A B C : Obj} (e : _root_.Rel Obj.one.El B.El) (f : _root_.Rel (B.prod A).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (g : _root_.Rel (C.prod A).El C.El) (S : _root_.Rel B.El C.El)
        (he : e' ≤ e ≫ S) (hS : Core.Rel.rprodMap S (𝟙 _) ≫ g ≤ f ≫ S) :
        Rel.Lang.nilDen° ≫ e' ⊔ (Core.Rel.graph fun p : List A.El × A.El => p.1 ++ [p.2])° ≫
            Core.Rel.rprodMap (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) f ≫ S) (𝟙 _) ≫ g ≤ Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) f ≫ S := by
      rw [← Rel.Lang.foldStep_ran]
      refine Rel.Lang.foldDen_comp_prefixed (fun w ⟨_, _, m, _, hm⟩ => ?_) fun v u x w hu hg => hS (v, x) w ⟨(u, x), ⟨hu, rfl⟩, hg⟩
      obtain ⟨v, hv, hs⟩ := he m w hm
      exact ⟨v, ⟨v, rfl, m, hv, hv⟩, hs⟩
    lean theorem relCataCompPostfixed' {A B C : Obj} (e : _root_.Rel Obj.one.El B.El) (f : _root_.Rel (B.prod A).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (g : _root_.Rel (C.prod A).El C.El) (S : _root_.Rel B.El C.El)
        (he : e ≫ S ≤ e') (hS : f ≫ S ≤ Core.Rel.rprodMap S (𝟙 _) ≫ g) :
        Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) f ≫ S ≤ Rel.Lang.nilDen° ≫ e' ⊔ (Core.Rel.graph fun p : List A.El × A.El => p.1 ++ [p.2])° ≫
            Core.Rel.rprodMap (Rel.Lang.foldDen (𝟙 _ ⊓ e° ≫ e) f ≫ S) (𝟙 _) ≫ g := by
      rw [← Rel.Lang.foldStep_ran]
      refine Rel.Lang.foldDen_comp_postfixed (fun v w ⟨_, _, m, _, hm⟩ hs => ⟨w, rfl, m, he m w ⟨v, hm, hs⟩, he m w ⟨v, hm, hs⟩⟩)
        fun v x v' w hf hs => ?_
      obtain ⟨⟨u, y⟩, ⟨hu, rfl⟩, hg⟩ := hS (v, x) w ⟨v', hf, hs⟩
      exact ⟨u, hu, hg⟩

-- not ported: mu_le (Freyd.Alg.mu_le, 06-recursive.typ:60): the core has it, `Rel.Core.Rel.mu_le`
-- not ported: mu_fixed (Freyd.Alg.mu_fixed, 06-recursive.typ:64): the core has it, `Rel.Core.Rel.mu_fix`
-- not ported: mu_rolling (Freyd.Alg.mu_rolling, 06-recursive.typ:567): rolling needs a mapping between hom-sets as a Lean function `fun`, which is not a relation (needs a rel primitive or prelude definition)
-- not ported: relCata_eq_mu (Freyd.Alg.relCata_eq_mu, 06-recursive.typ:77): `μ` of a Lean function `fun X => α° ≫ F(X) ≫ R`, which the language does not state
-- not ported: relCata_eq_nu (Freyd.Alg.relCata_eq_nu, 06-recursive.typ:78): `ν` of a Lean function `fun X => α° ≫ F(X) ≫ R`, which the language does not state
end Rel.Programs
