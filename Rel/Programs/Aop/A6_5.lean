import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §6.5 (`AOP/A6_5.lean`) as Lean declarations

Not ported: `inductive_of_comp_le` (`Inductive S` quantifies over relations, which a premise cannot state);
`member_const`, `member_prod`, `member_sum` (a `LaxMembership` on a relator F, which a program has no variable for);
`thm63_unique`, `thm63_entire`, `cor62`, `cor62_simple`, `cor63`, `thm64`, `thm64_forward`, `thm64_backward`,
`thm64_claim` (an abstract relator F, `InitialAlgebra F`, `Membership F`, `Inductive`). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.div_div_comp_le (06-recursive.typ:188): if `R R ⊑ S R` then `((X / R) / S) R R ⊑ X`. -/
theorem divDivCompLe (X : B ⟶ A) (R S : A ⟶ A) (h : R ≫ R ≤ S ≫ R) : (((X / R) / S) ≫ R) ≫ R ≤ X :=
  calc (((X / R) / S) ≫ R) ≫ R = ((X / R) / S) ≫ (R ≫ R) := by rel_step [] rfl
    _ ≤ ((X / R) / S) ≫ (S ≫ R) := Core.Rel.comp_mono le_rfl h
    _ = (((X / R) / S) ≫ S) ≫ R := by rel_step [] rfl
    _ ≤ (X / R) ≫ R := Core.Rel.comp_mono (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) (X / R)) le_rfl
    _ ≤ X := GaloisConnection.l_u_le (Core.Rel.galois_rdiv R) X

end Rel.Programs.Aop
