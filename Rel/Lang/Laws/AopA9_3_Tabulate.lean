import Rel.Programs.Prelude.Lean

/-! # Laws of freyd §9.3's tabulation (`AOP/A9_3_Bracket.lean`, `row` `col` `mct`), at the list datatype

The prelude's `tails` (`⦇nil τ, ⟨⟨π₁, π₂ at 0⟩ cons, π₂⟩ cons⦈ʳ`) lists the suffixes longest first, `[]` included;
its unfold on a non-empty list is what (9.10) `row-rec` cites, proved pointwise as it reads list cells. -/

namespace Rel.Prog
open Rel.Prelude

variable {A : Obj}

/-- `tails` is Mathlib's `List.tails`. -/
theorem tails_iff (xs : List A.El) (ys : List (List A.El)) : (tails : A.L ⟶ A.L.L) xs ys ↔ ys = xs.tails := by
  rw [tails, foldR_iff]
  induction xs generalizing ys with
  | nil =>
    rw [List.foldr_nil, tauRow]
    simp only [Relation.Comp, Core.Rel.graph, List.tails]
    rw [nil, Λ_elems]
    simp only [Rel.Lang.lamDen_iff]
    constructor
    · rintro ⟨b, ⟨-, h⟩, rfl⟩
      rw [List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)]
    · rintro rfl
      exact ⟨[], ⟨List.Pairwise.nil, fun b => by simp⟩, rfl⟩
  | cons x xs ih =>
    rw [List.foldr_cons]
    simp only [ih, exists_eq_left]
    cases xs <;> simp [Relation.Comp, Core.Rel.graph, Prog.pair, Core.Rel.rpair, cons, π₁, π₂, «at», List.tails]

/-- B&dM p.127 (`row-rec`'s first reason): on a non-empty list, `tails = ⟨𝟙, tail tails⟩ cons`. -/
@[rel law] theorem tailsUnfold : (dom («at» 0) ≫ tails : A.L ⟶ A.L.L) = dom («at» 0) ≫ ⟨𝟙, tail ≫ tails⟩ ≫ cons := by
  have htl : ∀ (x : A.El) (xs b : List A.El), (tail : A.L ⟶ A.L) (x :: xs) b ↔ b = xs := fun x xs b => by
    simp only [tail, cons, π₂, dom]
    simp [Relation.Comp, Core.Rel.graph, flip, sdiff]
    constructor
    · rintro (rfl | ⟨h, h'⟩)
      · rfl
      · exact absurd h.symm (h' h)
    · rintro rfl
      exact Or.inl rfl
  rw [nonEmptyRow]
  funext xs ys
  simp only [Relation.Comp, tails_iff]
  rcases xs with _ | ⟨x, xs⟩
  · simp
  · simp [Prog.pair, Core.Rel.rpair, Relation.Comp, tails_iff, cons, Core.Rel.graph, htl, List.tails]

end Rel.Prog
