import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of B&dM §6.6 selection sort (`AOP/A6_6b_SortConcrete.lean`) as Lean declarations

`select_proviso` is stated for any `K`, `P`, `S` (freyd's `ok`, `perm`, `select`).
Not ported: `orderedCata` (`ordered(Q) = ⦇nil, ok(Q) snoc⦈`, an induction over snoc lists, pointwise);
`selectionSort` (left-fold fusion `foldDen_le_comp` on the denotations); `sortRec` (the
converse of a fold unfolded one step, an induction over snoc lists). Their proofs stay in `Rel.Lang.Laws.AopA6_6b_SortConcrete`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- Freyd.Alg.RelSet.Sort.select_proviso (06-recursive.typ, B&dM p.153): from `select° ⊑ K snoc P`,
    `K (P×𝟙) = (P×𝟙) K` and `snoc P = (P×𝟙) snoc P`, `(P×𝟙) select° ⊑ K snoc P`. -/
theorem selectProviso {K : A.L × A ⟶ A.L × A} {P : A.L ⟶ A.L} {S : A.L ⟶ A.L × A}
    (hK : K ≫ (P × 𝟙) = (P × 𝟙) ≫ K) (hs : snoc ≫ P = ((P × 𝟙) ≫ snoc) ≫ P) (hsel : S° ≤ (K ≫ snoc) ≫ P) :
    (P × 𝟙) ≫ S° ≤ (K ≫ snoc) ≫ P :=
  calc (P × 𝟙) ≫ S° ≤ (P × 𝟙) ≫ ((K ≫ snoc) ≫ P) := Core.Rel.comp_mono le_rfl hsel
    _ = ((P × 𝟙) ≫ K) ≫ (snoc ≫ P) := by rel_step [] rfl
    _ = (K ≫ (P × 𝟙)) ≫ (snoc ≫ P) := by rel_step [] hK
    _ = K ≫ (((P × 𝟙) ≫ snoc) ≫ P) := by rel_step [] rfl
    _ = K ≫ (snoc ≫ P) := by rel_step [] hs
    _ = (K ≫ snoc) ≫ P := by rel_step [] rfl

end Rel.Programs.Aop
