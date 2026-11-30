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

theorem DepthForest.step {xs : List (Nat × Nat)} (h : DepthForest xs) :
    ∀ i, i + 1 < xs.length → dp xs (i + 1) ≤ dp xs i + 1 := by
  obtain ⟨st, hr, _⟩ := h
  exact (depthRun_step xs [] st hr).2.1

/-- The last position of a filtered `range c` is the last one satisfying `p`. -/
theorem getLast?_filter_range (p : Nat → Bool) : ∀ c v, ((List.range c).filter p).getLast? = some v ↔
    v < c ∧ p v = true ∧ ∀ i, v < i → i < c → p i = false
  | 0, v => by simp
  | c + 1, v => by
    rw [List.range_succ, List.filter_append]
    by_cases hp : p c = true
    · have e : [c].filter p = [c] := by simp [hp]
      rw [e, List.getLast?_concat, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega, hp, fun i h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hvc : v < c
        · have := h3 c hvc (by omega); rw [hp] at this; cases this
        · omega
    · have e : [c].filter p = [] := by simp at hp ⊢; exact hp
      rw [e, List.append_nil, getLast?_filter_range p c v]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2, fun i hi hi' => by
          by_cases hic : i = c
          · subst hic; simpa using hp
          · exact h3 i hi (by omega)⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hvc : v = c
        · subst hvc; rw [h2] at hp; cases hp rfl
        · exact ⟨by omega, h2, fun i hi hi' => h3 i hi (by omega)⟩

theorem parentOf_eq_some {xs : List (Nat × Nat)} {c v : Nat} : parentOf xs c = some v ↔
    v < c ∧ dp xs v + 1 = dp xs c ∧ ∀ i, v < i → i < c → dp xs i + 1 ≠ dp xs c := by
  unfold parentOf
  rw [getLast?_filter_range]
  simp only [dp, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]

/-- A depth that rises by at most one a row is met on the way up: from depth `< t` at `i` to depth `≥ t` at `i + n`. -/
theorem dp_ivt {xs : List (Nat × Nat)} (hs : ∀ i, i + 1 < xs.length → dp xs (i + 1) ≤ dp xs i + 1) {t : Nat} :
    ∀ n i, i + n < xs.length → dp xs i < t → t ≤ dp xs (i + n) → ∃ j, i < j ∧ j ≤ i + n ∧ dp xs j = t
  | 0, i, _, h1, h2 => by simp at h2; omega
  | n + 1, i, hl, h1, h2 => by
    have := hs i (by omega)
    by_cases he : dp xs (i + 1) = t
    · exact ⟨i + 1, by omega, by omega, he⟩
    · obtain ⟨j, a, b, c⟩ := dp_ivt hs (t := t) n (i + 1) (by omega) (by omega) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact h2)
      exact ⟨j, by omega, by omega, c⟩

/-- **The children of `v`** are the positions of depth `dp v + 1` inside its extent. -/
theorem mem_kids {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} (hv : v < xs.length) {c : Nat} :
    c ∈ kids xs v ↔ c < xs.length ∧ dp xs c = dp xs v + 1 ∧ v < c ∧ c < v + size xs v := by
  obtain ⟨s1, s2, s3, s4⟩ := size_spec hv
  have hmem : c ∈ kids xs v ↔ (c < xs.length ∧ dp xs c = dp xs v + 1) ∧ parentOf xs c = some v := by
    simp only [kids, List.mem_filter, levelOf, List.mem_range, beq_iff_eq, decide_eq_true_eq, dp]
  rw [hmem]
  constructor
  · rintro ⟨⟨hcl, hdc⟩, hpar⟩
    obtain ⟨hvc, hdv, hbt⟩ := parentOf_eq_some.1 hpar
    have deeper : ∀ i, v < i → i < c → dp xs v < dp xs i := fun i h1 h2 => by
      refine Decidable.byContradiction fun hle => ?_
      have hne := hbt i h1 h2
      by_cases heq : dp xs i = dp xs v
      · omega
      · obtain ⟨j, a, b, hj⟩ := dp_ivt h.step (t := dp xs v) (c - i) i (by omega) (by omega)
          (by rw [show i + (c - i) = c by omega]; omega)
        by_cases hjc : j = c
        · rw [hjc] at hj; omega
        · exact hbt j (by omega) (by omega) (by omega)
    refine ⟨hcl, hdc, hvc, ?_⟩
    refine Decidable.byContradiction fun hce => ?_
    by_cases hec : v + size xs v = c
    · have := s4 (by omega); rw [hec] at this; omega
    · have := deeper (v + size xs v) (by omega) (by omega)
      have := s4 (by omega); omega
  · rintro ⟨hcl, hdc, hvc, hce⟩
    exact ⟨⟨hcl, hdc⟩, parentOf_eq_some.2 ⟨hvc, hdc.symm, fun i h1 h2 => by have := s3 i h1 (by omega); omega⟩⟩

