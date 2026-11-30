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
  (levelOf xs (dp xs v + 1)).filter fun c => parentOf xs c == some v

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
    simp only [kids, List.mem_filter, levelOf, List.mem_range, beq_iff_eq, dp]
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

theorem count_map_eq {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (a : β) :
    ∀ l : List α, (l.map f).count a = (l.filter fun x => f x == a).length
  | [] => rfl
  | x :: l => by
    by_cases hx : f x = a <;> simp [hx, count_map_eq f a l]

theorem sum_ite_nodup (f : Nat → Nat) (v : Nat) : ∀ l : List Nat, l.Nodup → v ∈ l →
    (l.map fun i => if i = v then f i else 0).sum = f v
  | [], _, h => by simp at h
  | x :: l, hn, hm => by
    rw [List.nodup_cons] at hn
    by_cases hx : x = v
    · subst hx
      have : (l.map fun i => if i = x then f i else 0) = l.map fun _ => 0 :=
        List.map_congr_left fun i hi => by simp [show i ≠ x from fun e => hn.1 (e ▸ hi)]
      simp [this, List.map_const']
    · have hm' : v ∈ l := by simpa [Ne.symm hx] using hm
      simp [hx, sum_ite_nodup f v l hn.2 hm']

/-- **The arity is the number of children**: `levels_parents` counts the `some v` among level `dp v + 1`'s parents. -/
theorem kids_length {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} (hv : v < xs.length) :
    (kids xs v).length = (xs.getD v (0, 0)).2 := by
  have e1 : (kids xs v).length = ((levelOf xs (dp xs v)).flatMap fun i =>
      List.replicate (xs.getD i (0, 0)).2 (some i)).count (some v) := by
    rw [← levels_parents h (dp xs v), count_map_eq]; rfl
  have hn : (levelOf xs (dp xs v)).Nodup := List.nodup_range.filter _
  have hm : v ∈ levelOf xs (dp xs v) := by simp [levelOf, dp, hv]
  rw [e1, List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq, Option.some.injEq]
  exact sum_ite_nodup (fun i => (xs.getD i (0, 0)).2) v _ hn hm

theorem kids_sorted (xs : List (Nat × Nat)) (v : Nat) : (kids xs v).Pairwise (· < ·) :=
  (List.pairwise_lt_range.filter _).filter _

theorem sorted_lt {l : List Nat} (hl : l.Pairwise (· < ·)) {j x y : Nat} (hx : l[j]? = some x)
    (hy : l[j + 1]? = some y) : x < y := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hy
  exact List.pairwise_iff_getElem.1 hl j (j + 1) hj hj' (by omega)

/-- In a strictly increasing list, the entry after `x` is the least entry above `x`. -/
theorem sorted_succ {l : List Nat} (hl : l.Pairwise (· < ·)) {j x y m : Nat} (hx : l[j]? = some x)
    (hy : l[j + 1]? = some y) (hm : m ∈ l) (hxm : x < m) : y ≤ m := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  have hp := List.pairwise_iff_getElem.1 hl
  by_cases h1 : k ≤ j
  · by_cases h2 : k = j
    · subst h2; omega
    · have := hp k j hk hj (by omega); omega
  · by_cases h2 : k = j + 1
    · subst h2; exact Nat.le_refl _
    · exact Nat.le_of_lt (hp (j + 1) k hj' hk (by omega))

/-- In a strictly increasing list, the entry at index `j` that has no successor is the greatest. -/
theorem sorted_last {l : List Nat} (hl : l.Pairwise (· < ·)) {j x m : Nat} (hx : l[j]? = some x)
    (hy : l[j + 1]? = none) (hm : m ∈ l) : m ≤ x := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hj' : l.length ≤ j + 1 := by simpa using hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  by_cases h2 : k = j
  · subst h2; exact Nat.le_refl _
  · exact Nat.le_of_lt (List.pairwise_iff_getElem.1 hl k j hk hj (by omega))

/-- The first entry of a strictly increasing list is its least. -/
theorem sorted_first {l : List Nat} (hl : l.Pairwise (· < ·)) {x m : Nat} (hx : l[0]? = some x) (hm : m ∈ l) :
    x ≤ m := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  by_cases h2 : k = 0
  · subst h2; exact Nat.le_refl _
  · exact Nat.le_of_lt (List.pairwise_iff_getElem.1 hl 0 k hj hk (by omega))

/-- **Siblings are contiguous**: the child after `x` starts where `x`'s subtree ends. -/
theorem kids_next {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} (hv : v < xs.length) {j x y : Nat}
    (hx : (kids xs v)[j]? = some x) (hy : (kids xs v)[j + 1]? = some y) : y = x + size xs x := by
  have hxm := (mem_kids h hv).1 (List.mem_of_getElem? hx)
  have hym := (mem_kids h hv).1 (List.mem_of_getElem? hy)
  have hlt := sorted_lt (kids_sorted xs v) hx hy
  obtain ⟨s1, s2, s3, s4⟩ := size_spec hv
  obtain ⟨t1, t2, t3, t4⟩ := size_spec hxm.1
  have hge : x + size xs x ≤ y := Decidable.byContradiction fun hc => by
    have := t3 y hlt (by omega); omega
  have hdx := t4 (by omega)
  have hmem : x + size xs x ∈ kids xs v := by
    refine (mem_kids h hv).2 ⟨by omega, ?_, by omega, by omega⟩
    have := s3 (x + size xs x) (by omega) (by omega); omega
  have := sorted_succ (kids_sorted xs v) hx hy hmem (by omega)
  omega

/-- **The extent ends with the last child's**: the subtree of `v` closes where its last child's does. -/
theorem kids_last {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} (hv : v < xs.length) {j x : Nat}
    (hx : (kids xs v)[j]? = some x) (hy : (kids xs v)[j + 1]? = none) : v + size xs v = x + size xs x := by
  have hxm := (mem_kids h hv).1 (List.mem_of_getElem? hx)
  obtain ⟨s1, s2, s3, s4⟩ := size_spec hv
  obtain ⟨t1, t2, t3, t4⟩ := size_spec hxm.1
  have hle : x + size xs x ≤ v + size xs v := Decidable.byContradiction fun hc => by
    have := t3 (v + size xs v) (by omega) (by omega)
    have := s4 (by omega); omega
  refine Decidable.byContradiction fun hne => ?_
  have hdx := t4 (by omega)
  have hmem : x + size xs x ∈ kids xs v := by
    refine (mem_kids h hv).2 ⟨by omega, ?_, by omega, by omega⟩
    have := s3 (x + size xs x) (by omega) (by omega); omega
  have := sorted_last (kids_sorted xs v) hx hy hmem
  omega

/-- **The first child is the next row**, when the node has children. -/
theorem kids_first {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} (hv : v < xs.length)
    (ha : 0 < (xs.getD v (0, 0)).2) : (kids xs v)[0]? = some (v + 1) := by
  have hl := kids_length h hv
  obtain ⟨c, hc⟩ : ∃ c, (kids xs v)[0]? = some c := by
    cases e : (kids xs v)[0]? with
    | some c => exact ⟨c, rfl⟩
    | none => have := List.getElem?_eq_none_iff.1 e; omega
  have hcm := (mem_kids h hv).1 (List.mem_of_getElem? hc)
  obtain ⟨s1, s2, s3, s4⟩ := size_spec hv
  have hs := h.step v (by omega)
  have hmem : v + 1 ∈ kids xs v := by
    refine (mem_kids h hv).2 ⟨by omega, ?_, by omega, by omega⟩
    have := s3 (v + 1) (by omega) (by omega); omega
  have := sorted_first (kids_sorted xs v) hc hmem
  rw [hc]; congr 1; omega

/-- **A leaf's extent is itself.** -/
theorem size_leaf {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} (hv : v < xs.length)
    (ha : (xs.getD v (0, 0)).2 = 0) : size xs v = 1 := by
  have hl := kids_length h hv
  obtain ⟨s1, s2, s3, s4⟩ := size_spec hv
  refine Decidable.byContradiction fun hne => ?_
  have hs := h.step v (by omega)
  have hmem : v + 1 ∈ kids xs v := by
    refine (mem_kids h hv).2 ⟨by omega, ?_, by omega, by omega⟩
    have := s3 (v + 1) (by omega) (by omega); omega
  have := List.length_pos_of_mem hmem
  omega

/-- **Sibling order is level order** (the form `levels_block_children` states): the children of the `p`-th node `v` of its
level are the slice of level `dp v + 1` from `s = Σ_{i<p} arity` of length `arity v`, in the same order. -/
theorem kids_eq_slice {xs : List (Nat × Nat)} (h : DepthForest xs) {v p : Nat} (hp : (levelOf xs (dp xs v))[p]? = some v) :
    kids xs v = ((levelOf xs (dp xs v + 1)).drop
      (((levelOf xs (dp xs v)).take p).map fun i => (xs.getD i (0, 0)).2).sum).take (xs.getD v (0, 0)).2 := by
  have hnd : (levelOf xs (dp xs v)).Nodup := List.nodup_range.filter _
  obtain ⟨hlt, hv'⟩ := List.getElem?_eq_some_iff.1 hp
  have hsplit : levelOf xs (dp xs v) = (levelOf xs (dp xs v)).take p ++ v :: (levelOf xs (dp xs v)).drop (p + 1) := by
    have := List.take_append_drop p (levelOf xs (dp xs v))
    rw [List.drop_eq_getElem_cons hlt, hv'] at this; exact this.symm
  have hnd2 := hnd
  rw [hsplit, List.nodup_append, List.nodup_cons] at hnd2
  obtain ⟨_, ⟨hvs, _⟩, hdis⟩ := hnd2
  have e := levels_parents h (dp xs v)
  have hfl : (levelOf xs (dp xs v)).flatMap (fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) =
      ((levelOf xs (dp xs v)).take p).flatMap (fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) ++
        (List.replicate (xs.getD v (0, 0)).2 (some v) ++
          ((levelOf xs (dp xs v)).drop (p + 1)).flatMap (fun i => List.replicate (xs.getD i (0, 0)).2 (some i))) := by
    have := congrArg (fun l => l.flatMap fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) hsplit
    simp only [List.flatMap_append, List.flatMap_cons] at this; exact this
  rw [hfl] at e
  obtain ⟨L1a, L1bc, hL1, hma, hmbc⟩ := List.map_eq_append_iff.1 e
  obtain ⟨L1b, L1c, hbc, hmb, hmc⟩ := List.map_eq_append_iff.1 hmbc
  have hlA : L1a.length = (((levelOf xs (dp xs v)).take p).map fun i => (xs.getD i (0, 0)).2).sum := by
    have := congrArg List.length hma
    simpa [List.length_flatMap, Function.comp_def] using this
  have hlB : L1b.length = (xs.getD v (0, 0)).2 := by simpa using congrArg List.length hmb
  have hA : L1a.filter (fun c => parentOf xs c == some v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    have := congrArg (fun l => parentOf xs c ∈ l) hma
    have hm : parentOf xs c ∈ ((levelOf xs (dp xs v)).take p).flatMap
        (fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) := by
      rw [← hma]; exact List.mem_map_of_mem hc
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hm
    have := (List.mem_replicate.1 hr).2
    rw [this]
    simp only [beq_iff_eq, Option.some.injEq]
    exact fun e => hdis i hi v (by simp) e
  have hC : L1c.filter (fun c => parentOf xs c == some v) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    have hm : parentOf xs c ∈ ((levelOf xs (dp xs v)).drop (p + 1)).flatMap
        (fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) := by
      rw [← hmc]; exact List.mem_map_of_mem hc
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hm
    have := (List.mem_replicate.1 hr).2
    rw [this]
    simp only [beq_iff_eq, Option.some.injEq]
    exact fun e => hvs (e ▸ hi)
  have hB : L1b.filter (fun c => parentOf xs c == some v) = L1b := by
    rw [List.filter_eq_self]
    intro c hc
    have hm : parentOf xs c ∈ List.replicate (xs.getD v (0, 0)).2 (some v) := by
      rw [← hmb]; exact List.mem_map_of_mem hc
    simp [(List.mem_replicate.1 hm).2]
  unfold kids
  rw [hL1, hbc, List.filter_append, List.filter_append, hA, hB, hC, List.nil_append, List.append_nil,
    List.drop_left' hlA, List.take_left' hlB]

/-- The `j`-th child is the level's entry `s + j`: the position `levels_block_children` locates. -/
theorem kids_getElem? {xs : List (Nat × Nat)} (h : DepthForest xs) {v p j : Nat}
    (hp : (levelOf xs (dp xs v))[p]? = some v) (hj : j < (xs.getD v (0, 0)).2) :
    (kids xs v)[j]? = (levelOf xs (dp xs v + 1))[(((levelOf xs (dp xs v)).take p).map fun i => (xs.getD i (0, 0)).2).sum + j]? := by
  rw [kids_eq_slice h hp, List.getElem?_take, if_pos hj, List.getElem?_drop]

/-! ### Tree slices of a node and its children (FIXF-11h) -/

/-- **The sibling chain**: the children `kids v` from index `j` are the consecutive slices `rowSlices rows c szs`, given the
slice lengths (`hIH`: a `TreeOK` slice at `c > u` has the extent `size` of the forest node `b + c`); the last one ends where
the slices end. -/
theorem slice_chain {S : Type} (ar : S → Nat) {xs : List (Nat × Nat)} (h : DepthForest xs) (rows : List S) (b u : Nat)
    (hv : b + u < xs.length)
    (hIH : ∀ c sz, u < c → TreeOK ar (rowSlice rows c sz) → (rowSlice rows c sz).length = size xs (b + c)) :
    ∀ (szs : List Nat) (c j : Nat), j + szs.length = (kids xs (b + u)).length → c + szs.sum ≤ rows.length → u < c →
      (∀ s ∈ rowSlices rows c szs, TreeOK ar s) → (szs ≠ [] → (kids xs (b + u))[j]? = some (b + c)) →
      ((kids xs (b + u)).drop j).map (fun x => rowSlice rows (x - b) (size xs x)) = rowSlices rows c szs ∧
      (szs ≠ [] → ∃ x, (kids xs (b + u))[j + szs.length - 1]? = some x ∧ x + size xs x = b + c + szs.sum) := by
  intro szs
  induction szs with
  | nil =>
    intro c j hK _ _ _ _
    refine ⟨?_, fun hne => absurd rfl hne⟩
    rw [List.drop_eq_nil_of_le (by simp at hK; omega)]; rfl
  | cons s ss ih =>
    intro c j hK hfit hu hok hfirst
    have hk0 := hfirst (by simp)
    have hok0 := hok (rowSlice rows c s) (by simp [rowSlices])
    have hlen0 : (rowSlice rows c s).length = s := by
      simp only [rowSlice, List.length_take, List.length_drop]; simp at hfit; omega
    have hsz : size xs (b + c) = s := (hIH c s hu hok0).symm.trans hlen0
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hk0
    by_cases hss : ss = []
    · subst hss
      refine ⟨?_, fun _ => ⟨b + c, ?_, ?_⟩⟩
      · rw [List.drop_eq_getElem_cons hlt, List.map_cons, heq, hsz, Nat.add_sub_cancel_left,
          List.drop_eq_nil_of_le (by simp at hK; omega)]
        rfl
      · simpa using hk0
      · simp [hsz]
    · have hy : (kids xs (b + u))[j + 1]? = some (b + (c + s)) := by
        obtain ⟨y, hy⟩ : ∃ y, (kids xs (b + u))[j + 1]? = some y :=
          ⟨_, List.getElem?_eq_getElem (by cases ss with | nil => exact absurd rfl hss | cons _ _ => simp at hK; omega)⟩
        have := kids_next h hv hk0 hy
        rw [hsz] at this
        rw [hy, this]; congr 1; omega
      obtain ⟨ih1, ih2⟩ := ih (c + s) (j + 1) (by simp at hK ⊢; omega) (by simp at hfit ⊢; omega) (by omega)
        (fun t ht => hok t (by simp only [rowSlices, List.mem_cons]; exact Or.inr ht)) (fun _ => hy)
      refine ⟨?_, fun _ => ?_⟩
      · rw [List.drop_eq_getElem_cons hlt, List.map_cons, heq, hsz, Nat.add_sub_cancel_left, ih1]; rfl
      · obtain ⟨x, hx, hx'⟩ := ih2 hss
        refine ⟨x, ?_, ?_⟩
        · rw [show j + (s :: ss).length - 1 = j + 1 + ss.length - 1 by simp]; exact hx
        · simp only [List.sum_cons] at hx' ⊢; omega

/-- **A node's tree slice is its row and its children's slices** (`TreeOK` slice at `u` of `rows`, the rows of forest nodes
`b + u`): its length is the node's `size`, and the slices of the children `kids (b + u)` laid end to end follow the row. -/
theorem slice_kids {S : Type} (ar : S → Nat) {xs : List (Nat × Nat)} (h : DepthForest xs) (rows : List S) (b : Nat)
    (hrow : ∀ u (hu : u < rows.length), b + u < xs.length ∧ (xs.getD (b + u) (0, 0)).2 = ar rows[u]) :
    ∀ N u sz, rows.length - u ≤ N → TreeOK ar (rowSlice rows u sz) →
      (rowSlice rows u sz).length = size xs (b + u) ∧ ∃ r, rows[u]? = some r ∧
        rowSlice rows u sz = r :: ((kids xs (b + u)).map fun c => rowSlice rows (c - b) (size xs c)).flatten := by
  intro N
  induction N with
  | zero =>
    intro u sz hN hok
    have : rowSlice rows u sz = [] := by
      simp [rowSlice, List.drop_eq_nil_of_le (show rows.length ≤ u by omega)]
    rw [this] at hok; simp [TreeOK, treeNeed] at hok
  | succ N ih =>
    intro u sz hN hok
    obtain ⟨r, szs, hr, hlen, htot, hsl, hkids⟩ := treeSlice_cons ar rows u sz hok
    obtain ⟨hu, hur⟩ := List.getElem?_eq_some_iff.1 hr
    obtain ⟨hv, har⟩ := hrow u hu
    rw [hur] at har
    have hK := kids_length h hv
    rw [har] at hK
    have hfit : u + 1 + szs.sum ≤ rows.length := by
      have : (rowSlice rows u sz).length ≤ rows.length - u := by
        simp only [rowSlice, List.length_take, List.length_drop]; omega
      omega
    have hIH : ∀ c sz', u < c → TreeOK ar (rowSlice rows c sz') → (rowSlice rows c sz').length = size xs (b + c) :=
      fun c sz' hc hok' => (ih c sz' (by omega) hok').1
    by_cases hz : szs = []
    · subst hz
      have hk0 : (xs.getD (b + u) (0, 0)).2 = 0 := by rw [har]; simpa using hlen.symm
      refine ⟨by rw [size_leaf h hv hk0]; simpa using htot, r, hr, ?_⟩
      have : kids xs (b + u) = [] := List.length_eq_zero_iff.1 (by simp at hlen; omega)
      rw [hsl, this]; simp [rowSlices]
    · have hpos : 0 < szs.length := List.length_pos_iff.2 hz
      have hfirst : (kids xs (b + u))[0]? = some (b + u + 1) := kids_first h hv (by omega)
      obtain ⟨hmap, hlast⟩ := slice_chain ar h rows b u hv hIH szs (u + 1) 0 (by omega) hfit (by omega) hkids
        (fun _ => by rw [show b + (u + 1) = b + u + 1 by omega]; exact hfirst)
      obtain ⟨x, hx, hx'⟩ := hlast hz
      have hn : (kids xs (b + u))[0 + szs.length - 1 + 1]? = none := List.getElem?_eq_none (by omega)
      have := kids_last h hv hx hn
      rw [List.drop_zero] at hmap
      refine ⟨by omega, r, hr, ?_⟩
      rw [hsl, hmap]

/-- A slice is determined by its length: the slice of the length of `rowSlice rows p sz` is that slice. -/
theorem rowSlice_length_self {S : Type} (rows : List S) (p sz : Nat) :
    rowSlice rows p (rowSlice rows p sz).length = rowSlice rows p sz := by
  simp only [rowSlice, List.length_take, List.length_drop]
  by_cases h : sz ≤ rows.length - p
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]

/-- The payload row of forest node `v` of `cellForest`: `cellNodes` at `v`, second component. -/
def cellRow (n : Nat) (SN w : Nat → Nat) (v : Nat) : Nat := ((cellNodes n SN w).getD v (0, 0)).2

/-- **The cell-level slice facts**: node `u` of cell `i` is forest node `b + u` (`b` the widths of the earlier cells); its
`size` fits in the cell, the cell's slice of that size is one tree, and it is its row followed by the children's slices. -/
theorem cell_slice_kids {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    {xs : List (Nat × Nat)} (hxs : xs = cellForest ar rs ds n SN EN) (h : DepthForest xs)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i)
    (ht : ∀ i < n, TreeOK ar (rowSlice rs.toList (SN i) (EN i - SN i))) {i u b : Nat}
    (hbs : b = ((List.range i).map fun j => EN j - SN j).sum) (hi : i < n) (hu : u < EN i - SN i) :
    u + size xs (b + u) ≤ EN i - SN i ∧ TreeOK ar (rowSlice (rowSlice rs.toList (SN i) (EN i - SN i)) u (size xs (b + u))) ∧
    ∃ r, (rowSlice rs.toList (SN i) (EN i - SN i))[u]? = some r ∧ (kids xs (b + u)).length = ar r ∧
      rowSlice (rowSlice rs.toList (SN i) (EN i - SN i)) u (size xs (b + u)) =
        r :: ((kids xs (b + u)).map fun c => rowSlice (rowSlice rs.toList (SN i) (EN i - SN i)) (c - b) (size xs c)).flatten := by
  generalize hcell : rowSlice rs.toList (SN i) (EN i - SN i) = cell
  have hcl : cell.length = EN i - SN i := by
    have := hb i hi
    simp only [← hcell, rowSlice, List.length_take, List.length_drop, Array.length_toList]; omega
  have hlen : xs.length = ((List.range n).map fun j => EN j - SN j).sum := by
    rw [hxs, cellForest_length ar rs ds n SN EN hb, cellNodes_length]
  have hrow : ∀ u' (hu' : u' < cell.length), b + u' < xs.length ∧ (xs.getD (b + u') (0, 0)).2 = ar cell[u'] := by
    intro u' hu'
    rw [hcl] at hu'
    have hr : SN i + u' < rs.size := by have := hb i hi; omega
    refine ⟨?_, ?_⟩
    · have := sum_range_mono (fun j => EN j - SN j) (show i + 1 ≤ n by omega)
      simp only [sum_range_succ'] at this
      rw [hlen]; omega
    · have := cellForest_getD ar rs ds n SN EN hb hi hu' hr
      rw [← hxs, ← hbs] at this
      rw [this]
      simp [← hcell, rowSlice]
  obtain ⟨sz, hsz⟩ := treeSlice_exists ar cell (hcell ▸ ht i hi) u (by omega)
  obtain ⟨hlen', r, hr, hsl⟩ := slice_kids ar h cell b hrow (cell.length - u) u sz (Nat.le_refl _) hsz
  have e := rowSlice_length_self cell u sz
  have hfit : u + size xs (b + u) ≤ EN i - SN i := by
    rw [← hlen']; simp only [rowSlice, List.length_take, List.length_drop]; omega
  have hv := (hrow u (by omega)).1
  refine ⟨hfit, ?_, r, hr, ?_, ?_⟩
  · rw [← hlen', e]; exact hsz
  · have := kids_length h hv
    rw [(hrow u (by omega)).2] at this
    have hur := (List.getElem?_eq_some_iff.1 hr).2
    rw [this, hur]
  · rw [← hlen', e]; exact hsl

/-- **Every forest node of `cellForest` owns a tree slice of the payload rows**: for node `v` with payload row `cellRow v`,
the rows from there of length `size v` are one tree, its row `r` (`ar r` children) followed by the slices of `kids v`. -/
theorem forest_slices {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    {xs : List (Nat × Nat)} (hxs : xs = cellForest ar rs ds n SN EN) (h : DepthForest xs)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i)
    (ht : ∀ i < n, TreeOK ar (rowSlice rs.toList (SN i) (EN i - SN i))) :
    ∀ v < xs.length, ∃ r, rs.toList[cellRow n SN (fun j => EN j - SN j) v]? = some r ∧ (kids xs v).length = ar r ∧
      TreeOK ar (rowSlice rs.toList (cellRow n SN (fun j => EN j - SN j) v) (size xs v)) ∧
      rowSlice rs.toList (cellRow n SN (fun j => EN j - SN j) v) (size xs v) =
        r :: ((kids xs v).map fun c => rowSlice rs.toList (cellRow n SN (fun j => EN j - SN j) c) (size xs c)).flatten := by
  intro v hv
  have hlen : xs.length = ((List.range n).map fun j => EN j - SN j).sum := by
    rw [hxs, cellForest_length ar rs ds n SN EN hb, cellNodes_length]
  obtain ⟨i, hi, h1, h2⟩ := exists_run (fun j => EN j - SN j) n v (hlen ▸ hv)
  obtain ⟨b, hbs⟩ : ∃ b, b = ((List.range i).map fun j => EN j - SN j).sum := ⟨_, rfl⟩
  rw [← hbs] at h1 h2
  obtain ⟨u, rfl⟩ : ∃ u, v = b + u := ⟨v - b, by omega⟩
  have hu : u < EN i - SN i := by omega
  have hP : ∀ u', u' < EN i - SN i → cellRow n SN (fun j => EN j - SN j) (b + u') = SN i + u' := by
    intro u' hu'; rw [hbs]; unfold cellRow; rw [cellNodes_getD hi hu']
  obtain ⟨hfit, hok, r, hr, hK, hsl⟩ := cell_slice_kids ar rs ds n SN EN hxs h hb ht hbs hi hu
  have hG : ∀ u' sz, u' + sz ≤ EN i - SN i →
      rowSlice (rowSlice rs.toList (SN i) (EN i - SN i)) u' sz = rowSlice rs.toList (SN i + u') sz :=
    fun u' sz hf => rowSlice_rowSlice _ _ _ _ _ hf
  refine ⟨r, ?_, hK, ?_, ?_⟩
  · rw [hP u hu]; simpa [rowSlice, hu] using hr
  · rw [hP u hu, ← hG u _ hfit]; exact hok
  · rw [hP u hu, ← hG u _ hfit, hsl]
    congr 2
    apply List.map_congr_left
    intro c hc
    obtain ⟨hc1, hc2, hc3, hc4⟩ := (mem_kids h hv).1 hc
    have hcu : c - b < EN i - SN i := by omega
    obtain ⟨hfit', -⟩ := cell_slice_kids ar rs ds n SN EN hxs h hb ht hbs hi hcu
    have hcb : b + (c - b) = c := by omega
    rw [hcb] at hfit'
    have hPc : cellRow n SN (fun j => EN j - SN j) c = SN i + (c - b) := by
      have := hP (c - b) hcu; rwa [hcb] at this
    rw [hPc, hG _ _ hfit']

/-- Forest node `v` of `cellForest` is node `u` of cell `i`, and its payload row is `SN i + u`. -/
theorem cellRow_spec (n : Nat) (SN w : Nat → Nat) {v : Nat} (hv : v < ((List.range n).map w).sum) :
    ∃ i u, i < n ∧ u < w i ∧ v = ((List.range i).map w).sum + u ∧ cellRow n SN w v = SN i + u := by
  obtain ⟨i, hi, h1, h2⟩ := exists_run w n v hv
  obtain ⟨u, rfl⟩ : ∃ u, v = ((List.range i).map w).sum + u := ⟨v - ((List.range i).map w).sum, by omega⟩
  exact ⟨i, u, hi, by omega, rfl, by unfold cellRow; rw [cellNodes_getD hi (by omega)]⟩

/-- The sum over a prefix of a list is the sum over the range of its entries (`levels_block_children`'s form). -/
theorem take_sum_range (f : Nat → Nat) (l : List Nat) : ∀ p, p ≤ l.length →
    ((l.take p).map f).sum = ((List.range p).map fun i => f (l.getD i 0)).sum
  | 0, _ => by simp
  | p + 1, h => by
    have hp : p < l.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hp, sum_range_succ', ← take_sum_range f l p (by omega)]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, sum_append_nat, List.sum_cons,
      List.sum_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, Nat.add_zero]

/-- **The root of a nonempty cell** (FIXF-11j): the cell's first forest node `b` has payload row `SN i`, depth `0`, and its
depth-run extent is the whole cell (`cell_slice_kids` bounds `size ≤ width`; the cell and the `size` slice are both trees at
`SN i`, so `treeSlice_length_unique` makes them equal). -/
theorem cell_root {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    {xs : List (Nat × Nat)} (hxs : xs = cellForest ar rs ds n SN EN) (h : DepthForest xs)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i)
    (ht : ∀ i < n, TreeOK ar (rowSlice rs.toList (SN i) (EN i - SN i))) {i : Nat} (hi : i < n) (hu : SN i < EN i) :
    ∃ v < xs.length, v = ((List.range i).map fun j => EN j - SN j).sum ∧ cellRow n SN (fun j => EN j - SN j) v = SN i ∧
      dp xs v = 0 ∧ size xs v = EN i - SN i := by
  obtain ⟨b, hbs⟩ : ∃ b, b = ((List.range i).map fun j => EN j - SN j).sum := ⟨_, rfl⟩
  have hu0 : 0 < EN i - SN i := by omega
  have hrs : EN i ≤ rs.size := by have := hb i hi; omega
  have hlen : xs.length = ((List.range n).map fun j => EN j - SN j).sum := by
    rw [hxs, cellForest_length ar rs ds n SN EN hb, cellNodes_length]
  obtain ⟨hfit, hok, r, -⟩ := cell_slice_kids ar rs ds n SN EN hxs h hb ht hbs hi hu0
  have hG := rowSlice_rowSlice rs.toList (SN i) (EN i - SN i) 0 (size xs (b + 0)) (by omega)
  have hlu := treeSlice_length_unique ar rs.toList (SN i) (EN i - SN i) (size xs (b + 0)) (ht i hi)
    (by simp only [Nat.add_zero] at hG ⊢; rw [← hG]; simpa only [Nat.add_zero] using hok)
  have hs1 : (rowSlice rs.toList (SN i) (EN i - SN i)).length = EN i - SN i := by
    simp only [rowSlice, List.length_take, List.length_drop, Array.length_toList]; omega
  have hs2 : (rowSlice rs.toList (SN i) (size xs (b + 0))).length = size xs (b + 0) := by
    simp only [rowSlice, List.length_take, List.length_drop, Array.length_toList]; omega
  refine ⟨b, ?_, hbs, ?_, ?_, ?_⟩
  · have := sum_range_mono (fun j => EN j - SN j) (show i + 1 ≤ n by omega)
    simp only [sum_range_succ'] at this
    rw [hlen]; omega
  · have := cellNodes_getD (n := n) (SN := SN) (wN := fun j => EN j - SN j) hi hu0
    rw [Nat.add_zero] at this
    unfold cellRow; rw [hbs, this]; rfl
  · have := cellForest_getD ar rs ds n SN EN hb hi hu0 (by omega)
    rw [← hxs, ← hbs] at this
    unfold dp; rw [Nat.add_zero] at this; rw [this]; simp
  · rw [Nat.add_zero] at hlu hs2; omega

/-- Strictly increasing lists with the same members are equal. -/
theorem sorted_ext : ∀ {l l' : List Nat}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) → (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) (by simp)
  | x :: l, y :: l', hl, hl', h => by
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_self ..)) with e | hx'
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (List.mem_cons_self ..)) with e | hy'
        · exact e.symm
        · have := (List.pairwise_cons.1 hl').1 x hx'
          have := (List.pairwise_cons.1 hl).1 y hy'
          omega
    subst hxy
    congr 1
    refine sorted_ext (List.pairwise_cons.1 hl).2 (List.pairwise_cons.1 hl').2 fun z => ?_
    constructor
    · intro hz
      have hxz := (List.pairwise_cons.1 hl).1 z hz
      rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
      · omega
      · exact e
    · intro hz
      have hxz := (List.pairwise_cons.1 hl').1 z hz
      rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
      · omega
      · exact e

/-- **Level 0 of a cell forest lists the roots of its nonempty cells**, in cell order: a node of depth `0` is the first node
of a cell (the rest of the cell lies inside the root's `size`, `size_spec`), at `Σ_{<i} width`. -/
theorem levelOf_zero_cells {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    {xs : List (Nat × Nat)} (hxs : xs = cellForest ar rs ds n SN EN) (h : DepthForest xs)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i)
    (ht : ∀ i < n, TreeOK ar (rowSlice rs.toList (SN i) (EN i - SN i))) :
    levelOf xs 0 = ((List.range n).filter fun i => SN i < EN i).map fun i => ((List.range i).map fun j => EN j - SN j).sum := by
  have hlen : xs.length = ((List.range n).map fun j => EN j - SN j).sum := by
    rw [hxs, cellForest_length ar rs ds n SN EN hb, cellNodes_length]
  apply sorted_ext
  · exact List.pairwise_filter.2 (List.Pairwise.imp (fun h _ _ => h) List.pairwise_lt_range)
  · rw [List.pairwise_map, List.pairwise_filter]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb' hab h1 _ => ?_) List.pairwise_lt_range
    have := sum_range_mono (fun j => EN j - SN j) (show a + 1 ≤ b by omega)
    simp only [sum_range_succ'] at this
    simp only [decide_eq_true_eq] at h1
    omega
  · intro p
    simp only [levelOf, List.mem_filter, List.mem_range, beq_iff_eq, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨hp, hd⟩
      obtain ⟨i, hi, h1, h2⟩ := exists_run (fun j => EN j - SN j) n p (hlen ▸ hp)
      have hu : SN i < EN i := by simp only at h2; omega
      obtain ⟨v, hv, hvs, -, hdv, hsz⟩ := cell_root ar rs ds n SN EN hxs h hb ht hi hu
      refine ⟨i, ⟨hi, hu⟩, ?_⟩
      refine Classical.byContradiction fun hne => ?_
      have := (size_spec hv).2.2.1 p (by omega) (by omega)
      unfold dp at this hdv
      omega
    · rintro ⟨i, ⟨hi, hu⟩, rfl⟩
      obtain ⟨v, hv, hvs, -, hdv, -⟩ := cell_root ar rs ds n SN EN hxs h hb ht hi hu
      rw [← hvs]
      exact ⟨hv, hdv⟩

end Rel

