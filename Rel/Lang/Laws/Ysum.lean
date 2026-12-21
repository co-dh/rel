module public import Rel.Lang.DfnLaw public meta import Rel.Lang.DfnLaw @[expose] public section

/-! # The integer sum of `i64` words, and `sum` over non-negative words

`ysum` reads a list of words as integers and adds them; `sumDen_nn` is the den bridge: over non-negative words `sum`
is defined exactly where that integer sum is a word, and equals it. Here, below every program prelude, so that a module
of either prelude may use it. -/

namespace Rel.Lang
open Rel.Kernel

/-- The integer sum of a list of words. -/
def ysum (ys : List Int64) : Int := ys.foldr (fun a s => a.toInt + s) 0

theorem ysum_cons (y : Int64) (ys : List Int64) : ysum (y :: ys) = y.toInt + ysum ys := rfl

theorem ysum_snoc (ys : List Int64) (y : Int64) : ysum (ys ++ [y]) = ysum ys + y.toInt := by
  induction ys with
  | nil => simp [ysum]
  | cons a as ih => rw [List.cons_append, ysum_cons, ih, ysum_cons]; omega

theorem ysum_append (a b : List Int64) : ysum (a ++ b) = ysum a + ysum b := by
  induction a with
  | nil => simp [ysum]
  | cons x a ih => rw [List.cons_append, ysum_cons, ysum_cons, ih]; omega

theorem ysum_nonneg {ys : List Int64} (h : ∀ y ∈ ys, 0 ≤ y.toInt) : 0 ≤ ysum ys := by
  induction ys with
  | nil => simp [ysum]
  | cons y ys ih =>
    rw [ysum_cons]
    have := h y (by simp); have := ih fun z hz => h z (by simp [hz]); omega

/-- `sum` at `i64` over non-negative words: defined exactly where the integer sum is a word, and equal to it. -/
theorem sumDen_nn {ys : List Int64} (h : ∀ y ∈ ys, 0 ≤ y.toInt) (s : Int64) :
    sumDen .i64 ys s ↔ ysum ys < 2 ^ 63 ∧ s.toInt = ysum ys := by
  have hnul : ∀ x : Int64, 0 ≤ x.toInt → x ≠ Alg.nul := fun x hx e => by
    subst e; have : Alg.nul.toInt = -2 ^ 63 := by decide
    omega
  rw [sumDen_long_iff, List.filter_eq_self.2 fun y hy => by simpa using hnul y (h y hy)]
  clear hnul
  induction ys using List.reverseRecOn generalizing s with
  | nil =>
    rw [foldDen_empty]
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨by simp [ysum], rfl⟩
    · rintro ⟨-, hs⟩; exact ⟨0, Int64.toInt_inj.1 (by simp [ysum] at hs; rw [hs]; decide)⟩
  | append_singleton ys y ih =>
    have hy : 0 ≤ y.toInt := h y (by simp)
    have hys : ∀ z ∈ ys, 0 ≤ z.toInt := fun z hz => h z (by simp [hz])
    have h0 := ysum_nonneg hys
    rw [foldDen_snoc, ysum_append]
    have hsy : ysum [y] = y.toInt := by simp [ysum]
    rw [hsy]
    have hnul : ∀ x : Int64, 0 ≤ x.toInt → x ≠ Alg.nul := fun x hx e => by
      subst e; have : Alg.nul.toInt = -2 ^ 63 := by decide
      omega
    constructor
    · rintro ⟨u, hu, hs⟩
      obtain ⟨h1, h2⟩ := (ih hys u).1 hu
      obtain ⟨-, -, -, h4, rfl⟩ := (stepDen_add_iff _ _ _).1 hs
      refine ⟨by omega, ?_⟩
      rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]; omega
    · rintro ⟨h1, h2⟩
      have hb : -2 ^ 63 ≤ ysum ys ∧ ysum ys < 2 ^ 63 := ⟨by omega, by omega⟩
      refine ⟨Int64.ofInt (ysum ys), (ih hys _).2 ⟨hb.2, Int64.toInt_ofInt_of_le hb.1 hb.2⟩, ?_⟩
      have e1 := Int64.toInt_ofInt_of_le hb.1 hb.2
      refine (stepDen_add_iff _ _ _).2 ⟨hnul _ (by omega), hnul _ hy, by omega, by omega, ?_⟩
      apply Int64.toInt_inj.1
      rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]; omega

end Rel.Lang
