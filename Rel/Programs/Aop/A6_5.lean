module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §6.5 (`AOP/A6_5.lean`) as Lean declarations

The rest of §6.5 is generic over a relator F and lives in Core: `Inductive`, `inductive_of_comp_le`
(`Rel.Core.DivisionAllegory`); `Membership`, `thm63`, `thm63_unique`, `thm63_entire`, `cor62`, `cor62_simple`,
`cor63`, `thm64` and its steps (`Rel.Core`, `Rel/Core/Initial.lean`); `member_const`/`prod`/`sum` are the cases of
`Rel.Lang.PF.membership`. A program has no variable for a relator, so none is restated here. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Companion (6.5a), p.37 (Freyd.Alg.div_div_comp_le): if `R R ⊑ S R` then `((X / R) / S) R R ⊑ X`; the book's three
steps: `R² ⊑ S R`, `((X / R) / S) S ⊑ X / R`, `(X / R) R ⊑ X`. -/
theorem divDivCompLe (X : B ⟶ A) (R S : A ⟶ A) (h : R ≫ R ≤ S ≫ R) : (((X / R) / S) ≫ R) ≫ R ≤ X :=
  calc (((X / R) / S) ≫ R) ≫ R ≤ ((X / R) / S) ≫ (S ≫ R) := by rel_step [] (Core.Rel.comp_mono (le_refl ((X / R) / S)) h)
    _ ≤ (X / R) ≫ R := by
        rel_step [] (Core.Rel.comp_mono (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) (X / R)) (le_refl R))
    _ ≤ X := GaloisConnection.l_u_le (Core.Rel.galois_rdiv R) X

end Rel.Programs.Aop
