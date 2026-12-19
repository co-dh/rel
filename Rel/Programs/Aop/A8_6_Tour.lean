module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.TourDen

@[expose] public section

rel_module

/-! # Laws of AOP §8.6 bitonic tours (`AOP/A8_6_Tour.lean`) as Lean declarations

The program is `Rel.Programs.Bitonic` (`wrap`, `replaceHead`, `start`, `dropl`, `dropr`, `spec`, `step`, `tour`) on
journeys `[C] × (C × C)`, whose fold is `⦇e, f⦈ʳₚ`; `TourDen` reads it on elements and proves tour-mono at freyd's
`Q ≜ R ∩ next₂ next₂° ∩ head₂ head₂°` for the cost `outcost + incost` at a city cost `tc` (`monoL`, `monoR`).
freyd's `replaceHead_eq` is `TourDen.replaceHeadGraph`, `tour_mono_dropl`/`tour_mono_dropr` are `monoL`/`monoR`,
`tour_sort_dropl`/`tour_sort_dropr` are `tourThin`'s `ord₁`/`ord₂` (`⊤` sorts nothing). -/

-- not ported: Q_apply (Freyd.Alg.RelSet.Tour.Q_apply, 08-thinning.typ:1038): pointwise ↔ restatement of the host `Q`, no relation statement
-- not ported: Q_eq (Freyd.Alg.RelSet.Tour.Q_eq, 08-thinning.typ:1010): the definition of `Q` (`TourDen.Q`), a syntactic identity
-- not ported: R_apply (Freyd.Alg.RelSet.Tour.R_apply, 08-thinning.typ:1034): pointwise ↔ restatement of the host `R`, no relation statement
-- not ported: R_eq (Freyd.Alg.RelSet.Tour.R_eq, 08-thinning.typ:1001): the definition of `R ≜ cost ≤ cost°` (`TourDen.R`), a syntactic identity
-- not ported: run_kept (Freyd.Alg.RelSet.Tour.run_kept, 08-thinning.typ:1100): host `List`/`Int` evaluation by `rfl`, no relation statement
-- not ported: run_tour (Freyd.Alg.RelSet.Tour.run_tour, 08-thinning.typ:1097): host `List`/`Int` evaluation by `rfl`, no relation statement
-- not ported: tour_laws_defn (Freyd.Alg.RelSet.Tour.tour_laws_defn, 08-thinning.typ:1077): `rfl` unfolding; `spec` is `[start, dropl ∪ dropr]` by definition

open Rel Rel.Prog Rel.Prelude Rel.Programs.Bitonic

namespace Rel.Programs.Aop

variable {C : Obj}

/-- Companion tour-laws (§8.6, row `RelSet.Tour.tour_laws` of 08-thinning.typ §1067, PDF p.21; B&dM p.215), freyd `tour_laws`: the thinned fold refines the specification,
    `⦇cpL ⟨list [start, dropl], list [start, dropr]⟩ merge(⊤) thinL(Q)⦈ minL(R) ⊑ Λ⦇[start, dropl ∪ dropr]⦈ est(R)`,
    Theorem 8.2 (`thinningFold`) at the journeys' algebra `listParam` (`foldRPInitial`) and `tourThin`, with the
    body split (`tourBody`) and every journey's tours finite (`tourDom`). The book's premises: `Q` a preorder below
    the preorder `R`, tour-mono (`hl`, `hr`); at the cost's `Q`, `R` they are `qRefl`, `qTrans`, `qR`, `rTrans`,
    `monoL`, `monoR`. -/
theorem tourLaws (Q R : Tour C ⟶ Tour C) (hQ1 : 𝟙 ≤ Q) (hQ : Q ≫ Q ≤ Q) (hQR : Q ≤ R) (hR : R ≫ R ≤ R)
    (hl : [inl, (𝟙 × Q) ≫ inr] ≫ [start, dropl] ≤ ([start, dropl] : Obj.F (C × C) (Tour C) C ⟶ Tour C) ≫ Q)
    (hr : [inl, (𝟙 × Q) ≫ inr] ≫ [start, dropr] ≤ ([start, dropr] : Obj.F (C × C) (Tour C) C ⟶ Tour C) ≫ Q) :
    (⦇inl ≫ step Q, inr ≫ step Q⦈ʳₚ ≫ setify ≫ est R : Journey C ⟶ Tour C) ≤ Λ ⦇start, dropl ⊔ dropr⦈ʳₚ ≫ est R :=
  calc (⦇inl ≫ step Q, inr ≫ step Q⦈ʳₚ ≫ setify ≫ est R : Journey C ⟶ Tour C)
      = 𝟙 ≫ ⦇inl ≫ step Q, inr ≫ step Q⦈ʳₚ ≫ setify ≫ est R := by rel_step [] Relation.eq_comp.symm
    _ ≤ Λ ⦇start, dropl ⊔ dropr⦈ʳₚ ≫ est R :=
      thinningFold (I C) (Rel.Lang.listPlusCp (C.prod C) C) (tourThin Q R hQ1 hQ hQR hR hl hr) 𝟙 _ _ _ _
        (foldRPInitial _ _) (foldRPInitial _ _) specGraph tourE (tourBody Q hQ1 hQ _) tourDom

end Rel.Programs.Aop
