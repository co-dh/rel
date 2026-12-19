module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of AOP §1.7 (`AOP/A1_7_Pointfree.lean`) as Lean declarations

`cond(K, D, R, S) ≜ dom(K) R ∪ dom(D) S` is written out.
`pairConditional` cites the law `pairDomOutl` (Prog.lean, products). `zipNatural`, `filterPointfree`, `cfilterIff` keep
their proofs in `Rel.Lang.Laws.AopA1_7_Pointfree` (an induction over the lists, stated on the denotations). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C E G : Obj}

/-- Companion §1.7, law (1.11) of (1.7a) step 3, p.8 (Freyd.Alg.conditional_comp): `cond(K, J, R, S) T = cond(K, J, R T, S T)`. -/
theorem conditionalComp (K : A ⟶ B) (J : A ⟶ C) (R S : A ⟶ E) (T : E ⟶ G) :
    (dom K ≫ R ⊔ dom J ≫ S) ≫ T = dom K ≫ (R ≫ T) ⊔ dom J ≫ (S ≫ T) :=
  calc (dom K ≫ R ⊔ dom J ≫ S) ≫ T = dom K ≫ (R ≫ T) ⊔ dom J ≫ (S ≫ T) := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (dom K ≫ R) (dom J ≫ S) T)

/-- Companion §1.7, laws (1.10) and (1.1) of (1.7a) step 6, p.8 (Freyd.Alg.pair_conditional): `⟨𝟙, p⟩ cond(π₂K, π₂D, π₁R, π₁S) = cond(pK, pD, R, S)`. -/
theorem pairConditional (p : A ⟶ C) (K : C ⟶ B) (D : C ⟶ G) (R S : A ⟶ E) :
    ⟨𝟙, p⟩ ≫ (dom (π₂ ≫ K) ≫ π₁ ≫ R ⊔ dom (π₂ ≫ D) ≫ π₁ ≫ S) = dom (p ≫ K) ≫ R ⊔ dom (p ≫ D) ≫ S :=
  calc ⟨𝟙, p⟩ ≫ (dom (π₂ ≫ K) ≫ π₁ ≫ R ⊔ dom (π₂ ≫ D) ≫ π₁ ≫ S)
        = ⟨𝟙, p⟩ ≫ dom (π₂ ≫ K) ≫ π₁ ≫ R ⊔ ⟨𝟙, p⟩ ≫ dom (π₂ ≫ D) ≫ π₁ ≫ S := by
          rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (pair 𝟙 p) (dom (π₂ ≫ K) ≫ π₁ ≫ R) (dom (π₂ ≫ D) ≫ π₁ ≫ S))
    _ = dom (p ≫ K) ≫ R ⊔ ⟨𝟙, p⟩ ≫ dom (π₂ ≫ D) ≫ π₁ ≫ S := by rel_step [] (pairDomOutl p K R)
    _ = dom (p ≫ K) ≫ R ⊔ dom (p ≫ D) ≫ S := by rel_step [] (pairDomOutl p D S)

end Rel.Programs.Aop

