module

public import Rel.RepLevels
public import Rel.RepCata

@[expose] public section

/-! The shape of a `DepthForest` (FIXF-11f): the extent `size v` of a node's subtree, and the order of its children in
level `d + 1`. Everything is read off the depth column `dp` and `levels_parents`: a row's depth is at most one more than
its predecessor's (the scan's closing rule), so the depths between a node and a later row of depth `d + 1` cannot dip to
`d` without being a row of depth `d`. -/

namespace Rel

/-- The depth of row `i`. -/
def dp (xs : List (Nat × Nat)) (i : Nat) : Nat := (xs.getD i (0, 0)).1

/-- The rows from the head of `l` that are deeper than `d`. -/
def runLen (d : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: r => if d < x.1 then runLen d r + 1 else 0

/-- The extent of node `v`'s subtree in preorder: itself and the following rows deeper than it (the rows the scan keeps
open until a row of depth `≤ dp v` closes them). -/
def size (xs : List (Nat × Nat)) (v : Nat) : Nat := 1 + runLen (dp xs v) (xs.drop (v + 1))

/-- The children of node `v`: the positions of level `dp v + 1` whose parent is `v`. -/
def kids (xs : List (Nat × Nat)) (v : Nat) : List Nat :=
  (levelOf xs (dp xs v + 1)).filter fun c => parentOf xs c = some v

theorem runLen_spec (d : Nat) : ∀ l : List (Nat × Nat), runLen d l ≤ l.length ∧
    (∀ i < runLen d l, d < (l.getD i (0, 0)).1) ∧ (runLen d l < l.length → (l.getD (runLen d l) (0, 0)).1 ≤ d)
  | [] => by simp [runLen]
  | x :: r => by
    obtain ⟨h1, h2, h3⟩ := runLen_spec d r
    by_cases hx : d < x.1
    · simp only [runLen, hx, ↓reduceIte, List.length_cons]
      refine ⟨by omega, fun i hi => ?_, fun hl => ?_⟩
      · cases i with
        | zero => simpa using hx
        | succ i => simpa using h2 i (by omega)
      · simpa using h3 (by omega)
    · simp [runLen, hx]; omega

theorem getD_drop' (xs : List (Nat × Nat)) (n i : Nat) : (xs.drop n).getD i (0, 0) = xs.getD (n + i) (0, 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The extent `e = v + size v` of node `v < |xs|`: rows strictly between `v` and `e` are deeper than `v`, and the row
`e`, if it exists, is not. -/
theorem size_spec {xs : List (Nat × Nat)} {v : Nat} (hv : v < xs.length) :
    v + 1 ≤ v + size xs v ∧ v + size xs v ≤ xs.length ∧ (∀ i, v < i → i < v + size xs v → dp xs v < dp xs i) ∧
      (v + size xs v < xs.length → dp xs (v + size xs v) ≤ dp xs v) := by
  obtain ⟨h1, h2, h3⟩ := runLen_spec (dp xs v) (xs.drop (v + 1))
  simp only [List.length_drop] at h1
  simp only [getD_drop'] at h2 h3
  have e : v + size xs v = v + 1 + runLen (dp xs v) (xs.drop (v + 1)) := by simp [size]; omega
  refine ⟨by simp [size], by omega, fun i hi hi' => ?_, fun hl => ?_⟩
  · have := h2 (i - (v + 1)) (by omega)
    rw [show v + 1 + (i - (v + 1)) = i by omega] at this
    exact this
  · rw [e] at hl ⊢; exact h3 (by simp only [List.length_drop]; omega)

/-- The scan's depth bounds: the first row's depth is at most the stack's height, and each row is at most one deeper than
the row before; after rows `xs` the stack is one longer than the last depth. -/
theorem depthRun_step : ∀ (xs : List (Nat × Nat)) (st st' : List Nat), depthRun st xs = some st' →
    (∀ x ∈ xs.head?, x.1 ≤ st.length) ∧ (∀ i, i + 1 < xs.length → dp xs (i + 1) ≤ dp xs i + 1) ∧
      ∀ x ∈ xs.getLast?, st'.length = x.1 + 1
  | [], st, st', h => by
    simp only [depthRun, Option.some.injEq] at h
    simp [h]
  | (d, a) :: xs, st, st', h => by
    simp only [depthRun] at h
    cases hs : depthStep st (d, a) with
    | none => simp [hs] at h
    | some s2 =>
      rw [hs, Option.bind_some] at h
      obtain ⟨_, _, _, _, _, o6, o7⟩ := depthStep_owe hs
      obtain ⟨i1, i2, i3⟩ := depthRun_step xs s2 st' h
      refine ⟨by simpa using o6, fun i hi => ?_, fun x hx => ?_⟩
      · cases i with
        | zero =>
          cases xs with
          | nil => simp at hi
          | cons y ys => have := i1 y (by simp); simp only [dp, List.getD_cons_zero, List.getD_cons_succ]; omega
        | succ i => simpa [dp] using i2 i (by simpa using hi)
      · cases xs with
        | nil => simp only [depthRun, Option.some.injEq] at h; subst h; simp at hx; subst hx; simpa using o7
        | cons y ys => exact i3 x (by simpa using hx)

end Rel
