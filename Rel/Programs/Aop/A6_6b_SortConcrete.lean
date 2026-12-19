module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of B&dM §6.6 selection sort (`AOP/A6_6b_SortConcrete.lean`) as Lean declarations

`select_proviso` is stated for any `K`, `P`, `S` (freyd's `ok`, `perm`, `select`).
`sortRec` is the converse of `foldLCancel`. Not ported: `orderedCata` (`ordered(Q) = ⦇nil, ok(Q) snoc⦈`: the prelude's
`ordered` is `𝟙 − dom(tails …)`, and no law relates `tails` to a fold); `selectionSort` (left-fold fusion on the
denotations). Their proofs stay in `Rel.Lang.Laws.AopA6_6b_SortConcrete`. -/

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

/-- Freyd.Alg.RelSet.Sort.sort_rec (companion 6.6d, 06-recursive.typ:344, B&dM p.153): the converse of the fold
    unfolds one `select` at a time, `⦇e, S°⦈° = e° nil ∪ S (⦇e, S°⦈° × 𝟙) snoc`; the converse of the fold's own
    equation `foldLCancel`. -/
theorem sortRec (e : Obj.one ⟶ A.L) (S : A.L ⟶ A.L × A) :
    (⦇e, S°⦈ : A.L ⟶ A.L)° = e° ≫ nil ⊔ S ≫ (⦇e, S°⦈° × 𝟙) ≫ Row.snoc :=
  calc (⦇e, S°⦈ : A.L ⟶ A.L)° = (nil° ≫ e ⊔ Row.snoc° ≫ (⦇e, S°⦈ × 𝟙) ≫ S°)° := by rel_step [nil] (foldLCancel e S°)
    _ = (nil° ≫ e)° ⊔ (Row.snoc° ≫ (⦇e, S°⦈ × 𝟙) ≫ S°)° := by rel_step [] rfl
    _ = e° ≫ nil ⊔ S ≫ (⦇e, S°⦈ × 𝟙)° ≫ Row.snoc := by rel_step [] rfl
    _ = e° ≫ nil ⊔ S ≫ (⦇e, S°⦈° × 𝟙) ≫ Row.snoc := by rel_step [] (Core.BiRelator.map_recip Core.BiRelator.prod ⦇e, S°⦈ 𝟙)

end Rel.Programs.Aop
