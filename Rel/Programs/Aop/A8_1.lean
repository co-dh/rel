import Rel.Programs.Prelude
import Rel.Programs.Prelude.SourceLean
import Rel.Lang.Laws.AopA8_1

/-! # Laws of freyd §8.1 (`AOP/A8_1.lean`), in Rel

Each theorem is named after the last component of its freyd declaration, with the declaration and the companion
position (chapter file : line) beside it. `thin(Q) = (∋/∋) ∩ (∋° \ (Q° ∋°))` (freyd `thinRel Q`, with `∋/∋` written
`(∋° \ ∋°)°`) is not a definition of the program: its `∋°` runs only after a relation that supplies the keys of the
elements, so a body without one is refused (`the converse of ∋ does not run on demand`). Each statement therefore
writes it inline after a relation `X : β ⟶ [α]`, which is the stronger form (`X = 𝟙` is the freyd statement). -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA8_1 where
    theorem singletonMapCompEps : τ ∋ = 𝟙 by Rel.Lang.Tm.singleton_comp_eps_den  -- Freyd.Alg.singletonMap_comp_eps, 00-laws.typ:442
    lean theorem singletonMapCompEps' {A : Obj} :
        (τ : _root_.Rel A.El (Obj.set A).El) ≫ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen) = 𝟙 A.El :=
      preludeLean.lamEps _ preludeLean.lamIdDom
    theorem recipCompLamLeRecipEps(T : B ⟶ A) : T° Λ(T) ⊑ ∋° by Rel.Lang.Tm.recip_comp_lam_le_den  -- Freyd.Alg.recip_comp_Λ_le_recip_eps, 00-laws.typ:428
    lean theorem recipCompLamLeRecipEps' {A B : Obj} (T : _root_.Rel B.El A.El) :
        T° ≫ (Rel.Lang.lamDen T ≫ Rel.Lang.elemsDen°) ≤ (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)° :=
      fun a s ⟨b, hT, hs⟩ => (Rel.Lang.elemsDen_memDen s a).2 (((Rel.Lang.lamSet_iff T b s).1 hs a).2 hT)
    theorem thinRelCompEpsLe(X : B ⟶ [A], Q : A ⟶ A) : X ((∋° \ ∋°)° ∩ (∋° \ (Q° ∋°))) ∋ ⊑ X ∋ by Rel.Lang.Tm.thin_comp_eps_le_den  -- Freyd.Alg.thinRel_comp_eps_le, 08-thinning.typ:35
    -- `\` at the whole types is `Core.Rel.ldiv`, and `∋` on lists `memDen`
    lean theorem thinRelCompEpsLe' {A B : Obj} (X : _root_.Rel B.El (Obj.arr A).El) (Q : _root_.Rel A.El A.El) :
        (X ≫ ((Core.Rel.ldiv Rel.Lang.memDen° Rel.Lang.memDen°)° ⊓
          Core.Rel.ldiv Rel.Lang.memDen° (Q° ≫ Rel.Lang.memDen°))) ≫ Rel.Lang.memDen ≤ X ≫ Rel.Lang.memDen :=
      fun _ a ⟨_, ⟨l0, hX, h1, _⟩, h2⟩ => ⟨l0, hX, h1 a h2⟩
    theorem thinRelMono(X : B ⟶ [A], Q : A ⟶ A, R : A ⟶ A) if Q ⊑ R then X ((∋° \ ∋°)° ∩ (∋° \ (Q° ∋°))) ⊑ X ((∋° \ ∋°)° ∩ (∋° \ (R° ∋°))) by Rel.Lang.Tm.thin_mono_den  -- Freyd.Alg.thinRel_mono, 08-thinning.typ:41
    lean theorem thinRelMono' {A B : Obj} (X : _root_.Rel B.El (Obj.arr A).El) (Q R : _root_.Rel A.El A.El) (h : Q ≤ R) :
        X ≫ ((Core.Rel.ldiv Rel.Lang.memDen° Rel.Lang.memDen°)° ⊓ Core.Rel.ldiv Rel.Lang.memDen° (Q° ≫ Rel.Lang.memDen°)) ≤
          X ≫ ((Core.Rel.ldiv Rel.Lang.memDen° Rel.Lang.memDen°)° ⊓ Core.Rel.ldiv Rel.Lang.memDen° (R° ≫ Rel.Lang.memDen°)) :=
      fun _ _ ⟨l0, hX, h1, h2⟩ => ⟨l0, hX, h1, fun a ha => let ⟨c, hq, hc⟩ := h2 a ha; ⟨c, h c a hq, hc⟩⟩
    theorem idLeThinRel(X : B ⟶ [A], Q : A ⟶ A) if 𝟙 ⊑ Q then X ⊑ X ((∋° \ ∋°)° ∩ (∋° \ (Q° ∋°))) by Rel.Lang.Tm.refl_le_thin_den  -- Freyd.Alg.id_le_thinRel, 08-thinning.typ:43
    lean theorem idLeThinRel' {A B : Obj} (X : _root_.Rel B.El (Obj.arr A).El) (Q : _root_.Rel A.El A.El) (h : 𝟙 A.El ≤ Q) :
        X ≤ X ≫ ((Core.Rel.ldiv Rel.Lang.memDen° Rel.Lang.memDen°)° ⊓ Core.Rel.ldiv Rel.Lang.memDen° (Q° ≫ Rel.Lang.memDen°)) :=
      fun _ l hX => ⟨l, hX, fun _ h' => h', fun a ha => ⟨a, h a a rfl, ha⟩⟩

-- not ported: le_Λ_comp_thinRel_iff (Freyd.Alg.le_Λ_comp_thinRel_iff, 08-thinning.typ:33): an `↔` of two conjunctions; its halves need Λ(S) thin(Q), whose `∋/∋` is refused without keys of β (S supplies none for `S / ∋`)
-- not ported: recip_thinRel_comp_eps_le (08-thinning.typ:38): `thin(Q)° ∋ ⊑ ∋ Q` starts at the bare `[α]`, which has no universe to run `∋°` on; the form `X thin(Q)° ∋` is not a statement of the row
-- not ported: thinRel_trans (08-thinning.typ:43): two thin(Q) in sequence, the proof needs `recip_eps_comp_thinRel_le` (`∋° thin(Q) ⊑ Q° ∋°`), stated at the bare `∋°`
-- not ported: thinRel_comp_est, _cond1, _cond2 (08-thinning.typ:47,89,112; 09-dynamic.typ:175), est_comp_singletonMap_{cond1,cond2,le_thinRel} (08-thinning.typ:121,122,52), Λ_comp_est_comp_singletonMap_{cond1,cond2,le_thinRel} (08-thinning.typ:123,124,150): need `est` of a non-reflexive R (prelude est(Q) = freyd est(Q ∪ 𝟙)) together with the inline thin; not attempted
-- not ported: thinning, thinning_cond1, thinning_cond2, thinning_fusion, thinning_prefixed, thinning_est (08-thinning.typ:170,175,180,125,126,218): about an abstract relator F, `Alg F`, `InitialAlgebra F`
-- not ported: powerRel_thinRel_comp_bigUnion_{cond1,cond2,le} (08-thinning.typ:231,232,58): `powerRel` does not elaborate (A5_4: needs keys where none are supplied)

end Rel.Programs
