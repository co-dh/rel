import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.AopA7_7_TakeWhile
import Mathlib.Data.List.DropRight
open Rel Rel.Prog Rel.Prelude
/-! The rows `rdrop` `rtake` of the prelude (q's `-n_x` `-n#x`, owner D) are Mathlib's `List.rdrop` `List.rtake`:
    the den bridge, pointwise. -/

namespace Rel.Prelude
variable {A : Obj}


/-- The step of `rdrop`, the dual of `tail`: `xs` to `xs.dropLast`, `[]` to `[]`. -/
theorem initRP_iff (xs ys : List A.El) :
    (snoc° ≫ π₁ ⊔ (𝟙 - dom snoc°) : A.L ⟶ A.L) xs ys ↔ ys = xs.dropLast := by
  have hs : ∀ (u : A.L.El) (v : A.El) (w : A.L.El), (snoc : A.L × A ⟶ A.L) (u, v) w ↔ w = u ++ [v] :=
    fun u v w => snoc_iff u v w
  rcases List.eq_nil_or_concat xs with rfl | ⟨l, a, rfl⟩
  · simp only [Relation.Comp, flip, dom, π₁, Core.Rel.graph, Pi.sup_apply, sup_Prop_eq]
    simp only [Prod.exists, hs]
    simp [hs]
  · simp only [Relation.Comp, flip, dom, π₁, Core.Rel.graph, Pi.sup_apply, sup_Prop_eq]
    simp only [Prod.exists, hs]
    simp [hs]
    constructor
    · rintro (rfl | ⟨h, h'⟩)
      · rfl
      · simp_all
    · rintro rfl; exact Or.inl rfl

/-- Mathlib's `rdrop` one further is the last member off. -/
theorem rdrop_succ (xs : List A.El) (m : Nat) : (xs.rdrop m).dropLast = xs.rdrop (m + 1) := by
  simp only [List.rdrop, List.dropLast_eq_take, List.take_take, List.length_take]
  congr 1; omega

/-- `rdrop` is Mathlib's `List.rdrop`. -/
theorem rdrop_iff (n : Nat) (xs ys : List A.El) : (rdrop : Obj.nat × A.L ⟶ A.L) (n, xs) ys ↔ ys = xs.rdrop n := by
  unfold rdrop
  induction n generalizing ys with
  | zero => rw [foldNP_iff]; simp [π₂, Core.Rel.graph, List.rdrop, eq_comm]
  | succ m ih =>
    rw [foldNP_iff]
    simp only [Nat.add_one_ne_zero, false_and, false_or, Nat.add_right_cancel_iff, exists_eq_left', ih, exists_eq_left]
    refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ⟨xs.rdrop m, rfl, ?_⟩⟩
    · simp only [π₁, Core.Rel.π₁, Core.Rel.graph] at hc; subst hc
      exact ((initRP_iff _ _).1 h).trans (rdrop_succ xs m)
    · exact (initRP_iff _ _).2 (h.trans (rdrop_succ xs m).symm)

/-- `rtake` is Mathlib's `List.rtake`. -/
theorem rtake_iff (n : Nat) (xs ys : List A.El) : (rtake : Obj.nat × A.L ⟶ A.L) (n, xs) ys ↔ ys = xs.rtake n := by
  simp only [rtake, Relation.Comp, pair, Core.Rel.rpair, dom, Pi.inf_apply, inf_Prop_eq, π₁, π₂, Core.Rel.π₁,
    Core.Rel.π₂, Core.Rel.graph, flip, cat]
  simp
  constructor
  · rintro ⟨a, ha, hc⟩
    have ha := (rdrop_iff n xs a).1 ha
    have hc := (catRP_iff a ys xs).1 hc
    subst ha
    have := List.take_append_drop (xs.length - n) xs
    simp only [List.rtake, List.rdrop] at hc ⊢
    exact List.append_cancel_left (hc.symm.trans this.symm)
  · rintro rfl
    exact ⟨_, (rdrop_iff _ _ _).2 rfl, (catRP_iff _ _ _).2 (List.take_append_drop _ _).symm⟩
end Rel.Prelude
