module

public import Rel.RepCataStep
public import Rel.RepForestShape
public import Rel.RepCataSound

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `α°` at any `F` (FIXF-R1, `Vals.alphaConvK`): each root's children are the node rows of its cell one level below it,
each the cell of its own subtree. The subtree of a node of a `DepthForest`, its depths less the node's, is a
`DepthForest` (`DepthForest.sub`): that is the depth clause of each child cell. -/

namespace Rel
open Rel.Kernel Rel.Verify Enc Rel.Rep

/-- **Rows deeper than the levels `P` run above them**: while every row is deeper than `|P|`, the scan never closes a
level of `P`, so it runs on the levels above `P` with each depth less `|P|`. -/
theorem depthRun_shift (P : List Nat) : ∀ (rows : List (Nat × Nat)) (T st' : List Nat),
    (∀ x ∈ rows, P.length < x.1) → depthRun (T ++ P) rows = some st' →
    ∃ T', st' = T' ++ P ∧ depthRun T (rows.map fun x => (x.1 - P.length, x.2)) = some T'
  | [], T, st', _, h => by
    simp only [depthRun, Option.some.injEq] at h; subst h; exact ⟨T, rfl, rfl⟩
  | x :: rows, T, st', hd, h => by
    have hx := hd x (by simp)
    simp only [depthRun, depthStep] at h
    split at h
    · rename_i hdx
      simp only [Option.bind_some] at h
      by_cases h0 : T.sum = 0
      · rw [dropZ_zeros T P h0] at hdx
        have := dropZ_len P; omega
      · have e2 := dropZ_append P (T := T) (by omega)
        have hsum := dropZ_sum T
        rcases e : T.dropWhile (· == 0) with _ | ⟨t, r⟩
        · rw [e] at hsum; simp at hsum; omega
        · rw [e2, e] at hdx h
          obtain ⟨T', h1, h2⟩ := depthRun_shift P rows (x.2 :: (t - 1) :: r) st'
            (fun y hy => hd y (by simp [hy])) (by simpa using h)
          refine ⟨T', h1, ?_⟩
          simp only [List.map_cons, depthRun, depthStep, e]
          rw [if_pos (by simp at hdx ⊢; omega), Option.bind_some]; exact h2
    · simp at h

/-- **A node's subtree is a forest of one tree**: the rows `[v, v + size v)` of a `DepthForest`, each depth less
`dp v`. After row `v` the stack is its arity over `dp v` levels `P`; the subtree's rows are deeper (`size_spec`), so they
run above `P` (`depthRun_shift`), and they owe nothing at the end: the next row is no deeper than `v`, or the run ends. -/
theorem DepthForest.sub {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} (hv : v < xs.length) :
    DepthForest (((xs.drop v).take (size xs v)).map fun p => (p.1 - dp xs v, p.2)) := by
  obtain ⟨st, hr, hs⟩ := h
  obtain ⟨s1, s2, s3, s4⟩ := size_spec hv
  obtain ⟨k, hk⟩ : ∃ k, size xs v = k + 1 := ⟨size xs v - 1, by omega⟩
  have hB : (xs.drop v).take (size xs v) = xs[v] :: (xs.drop (v + 1)).take k := by
    rw [List.drop_eq_getElem_cons hv, hk, List.take_succ_cons]
  have hx : xs = xs.take v ++ (xs[v] :: (xs.drop (v + 1)).take k ++ xs.drop (v + size xs v)) := by
    rw [← hB, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hx, depthRun_append] at hr
  cases hA : depthRun [] (xs.take v) with
  | none => rw [hA] at hr; cases hr
  | some S1 =>
    rw [hA, Option.bind_some, depthRun_append] at hr
    cases hS : depthRun S1 (xs[v] :: (xs.drop (v + 1)).take k) with
    | none => rw [hS] at hr; cases hr
    | some S2 =>
      rw [hS, Option.bind_some] at hr
      simp only [depthRun] at hS
      cases hst : depthStep S1 xs[v] with
      | none => rw [hst] at hS; cases hS
      | some st2 =>
        rw [hst, Option.bind_some] at hS
        obtain ⟨P, rfl⟩ : ∃ P, st2 = xs[v].2 :: P := by
          unfold depthStep at hst; simp only at hst; split at hst
          · exact ⟨_, (Option.some.inj hst).symm⟩
          · cases hst
        have hP : P.length = dp xs v := by
          have := (depthStep_owe (d := xs[v].1) (a := xs[v].2) hst).2.2.2.2.2.2
          simp only [List.length_cons] at this; simp only [dp, List.getD_eq_getElem?_getD, hv,
            List.getElem?_eq_getElem, Option.getD_some]; omega
        have hdeep : ∀ y ∈ (xs.drop (v + 1)).take k, P.length < y.1 := fun y hy => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
          simp only [List.length_take, List.length_drop] at hi
          have := s3 (v + 1 + i) (by omega) (by omega)
          simp only [dp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show v + 1 + i < xs.length by omega),
            Option.getD_some] at this
          simp only [List.getElem_take, List.getElem_drop]; rw [hP]; simpa [dp, hv] using this
        obtain ⟨T', h1, h2⟩ := depthRun_shift P _ [xs[v].2] S2 hdeep (by simpa using hS)
        subst h1
        refine ⟨T', ?_, ?_⟩
        · rw [hB, List.map_cons]
          simp only [depthRun, depthStep, List.dropWhile_nil, List.length_nil]
          erw [if_pos (by simp [dp, hv])]; rw [Option.bind_some]
          rw [← hP]; exact h2
        · by_cases hT : T'.sum = 0
          · exact hT
          exfalso
          rcases hC : xs.drop (v + size xs v) with _ | ⟨y, C⟩
          · rw [hC] at hr; simp only [depthRun, Option.some.injEq] at hr; subst hr
            simp at hs; exact hT (by simp [hs.1])
          · have hy := s4 (by have := congrArg List.length hC; simp at this; omega)
            have hy' : y = xs[v + size xs v]'(by have := congrArg List.length hC; simp at this; omega) := by
              have := congrArg (·[0]?) hC; simp at this; exact Option.some.inj (this.symm.trans (List.getElem?_eq_getElem _))
            rw [hC] at hr; simp only [depthRun, depthStep] at hr
            split at hr
            · rename_i hdy
              rw [dropZ_append P (T := T') (by omega)] at hdy
              have hne : T'.dropWhile (· == 0) ≠ [] := fun e => by
                have := dropZ_sum T'; rw [e] at this; simp at this; omega
              have : 0 < (T'.dropWhile (· == 0)).length := List.length_pos_iff.2 hne
              simp only [List.length_append] at hdy
              simp only [dp, List.getD_eq_getElem?_getD, Option.getD_some, List.getElem?_eq_getElem
                (show v + size xs v < xs.length by have := congrArg List.length hC; simp at this; omega)] at hy
              rw [← hy'] at hy; have hP' : P.length = (xs[v]?.getD (0, 0)).1 := by rw [hP]; simp [dp, List.getD_eq_getElem?_getD]
              omega
            · simp at hr

/-- **A child of a cell root ends inside its cell**: in a forest of nonempty cells laid back to back, each spanned by
its root at depth 0, a depth-1 node `x` of cell `i` has its subtree within the cell, no depth-1 node inside it, and a
depth-1 node right after it unless the cell ends there. -/
theorem kid_end {xs : List (Nat × Nat)} {n : Nat} {w : Nat → Nat} (hL : xs.length = ((List.range n).map w).sum)
    (hc : ∀ i < n, 0 < w i ∧ dp xs ((List.range i).map w).sum = 0 ∧ size xs ((List.range i).map w).sum = w i)
    {i x : Nat} (hi : i < n) (h1 : ((List.range i).map w).sum ≤ x) (h2 : x < ((List.range i).map w).sum + w i)
    (hx : dp xs x = 1) :
    x + size xs x ≤ ((List.range i).map w).sum + w i ∧
    (x + size xs x < ((List.range i).map w).sum + w i → dp xs (x + size xs x) = 1) ∧
    ∀ t, x < t → t < x + size xs x → dp xs t ≠ 1 := by
  have hE : ((List.range i).map w).sum + w i ≤ xs.length := by
    have := sum_range_add w (i + 1) (n - (i + 1)); rw [Nat.add_sub_cancel' hi, sum_range_succ'] at this; omega
  obtain ⟨hw0, hr0, hrs⟩ := hc i hi
  have hrv : ((List.range i).map w).sum < xs.length := by omega
  obtain ⟨-, -, r3, -⟩ := size_spec hrv
  rw [hrs, hr0] at r3
  have hrx : ((List.range i).map w).sum < x := by
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact h
    · rw [← h, hr0] at hx; omega
  obtain ⟨s1, s2, s3, s4⟩ := size_spec (show x < xs.length by omega)
  rw [hx] at s3 s4
  refine ⟨?_, fun hlt => ?_, fun t ht1 ht2 => by have := s3 t ht1 ht2; omega⟩
  · refine Nat.le_of_not_lt fun hlt => ?_
    have hd := s3 _ (by omega) hlt
    have hn : i + 1 < n := by
      refine Nat.lt_of_not_le fun hn => ?_
      obtain rfl : n = i + 1 := by omega
      rw [sum_range_succ'] at hL; omega
    have := (hc (i + 1) hn).2.1; rw [sum_range_succ'] at this; omega
  · have := s4 (by omega); have := r3 _ (by omega) hlt; omega

/-- **The end of each child that `Vals.alphaConvK` computes**: over the depth-1 nodes `ws` in order, child `k` at `x` in
cell `i` ends at the smaller of the next child's start (`|xs|` past the last) and the cell's end, which is
`x + size x`. -/
theorem kid_next_end {xs : List (Nat × Nat)} {n : Nat} {w : Nat → Nat} (hL : xs.length = ((List.range n).map w).sum)
    (hc : ∀ i < n, 0 < w i ∧ dp xs ((List.range i).map w).sum = 0 ∧ size xs ((List.range i).map w).sum = w i)
    {k x : Nat} (hk : ((List.range xs.length).filter fun t => dp xs t == 1)[k]? = some x) :
    ∃ i < n, ((List.range i).map w).sum < x ∧ x < ((List.range i).map w).sum + w i ∧
      min ((((List.range xs.length).filter fun t => dp xs t == 1)[k + 1]?).getD xs.length)
        (((List.range i).map w).sum + w i) = x + size xs x := by
  have hs : ((List.range xs.length).filter fun t => dp xs t == 1).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hmem : ∀ t, t ∈ (List.range xs.length).filter (fun t => dp xs t == 1) ↔ t < xs.length ∧ dp xs t = 1 := by
    simp
  have hxm := (hmem x).1 (List.mem_of_getElem? hk)
  obtain ⟨i, hi, h1, h2⟩ := exists_run w n x (by omega)
  obtain ⟨e1, e2, e3⟩ := kid_end hL hc hi h1 h2 hxm.2
  have hE : ((List.range i).map w).sum + w i ≤ xs.length := by
    have := sum_range_add w (i + 1) (n - (i + 1)); rw [Nat.add_sub_cancel' hi, sum_range_succ'] at this; omega
  have hrx : ((List.range i).map w).sum < x := by
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact h
    · have := (hc i hi).2.1; rw [h] at this; omega
  have hsz := (size_spec hxm.1).1
  refine ⟨i, hi, hrx, h2, ?_⟩
  rcases hy : ((List.range xs.length).filter fun t => dp xs t == 1)[k + 1]? with _ | y
  · simp only [Option.getD_none]
    refine (Nat.min_eq_right hE).trans (Nat.le_antisymm e1 (Nat.le_of_not_lt fun hlt => ?_)).symm
    have := sorted_last hs hk hy ((hmem _).2 ⟨by omega, e2 (by omega)⟩); omega
  · simp only [Option.getD_some]
    have hym := (hmem y).1 (List.mem_of_getElem? hy)
    have hxy := sorted_lt hs hk hy
    have hge : x + size xs x ≤ y := Nat.le_of_not_lt fun hlt => e3 y hxy hlt hym.2
    rcases Nat.lt_or_eq_of_le e1 with hlt | heq
    · have := sorted_succ hs hk hy ((hmem _).2 ⟨by omega, e2 hlt⟩) (by omega); omega
    · omega

/-- **The depth-1 nodes are the cell roots' children, cell after cell**: `ws` (`whereCol` of `dp = 1`) is the
concatenation of `kids` of each root, so cell `i`'s children start at the arity sum of the roots before it. -/
theorem kids_cells {xs : List (Nat × Nat)} (h : DepthForest xs) {n : Nat} {w : Nat → Nat}
    (hL : xs.length = ((List.range n).map w).sum)
    (hc : ∀ i < n, 0 < w i ∧ dp xs ((List.range i).map w).sum = 0 ∧ size xs ((List.range i).map w).sum = w i) :
    ∀ N ≤ n, (List.range ((List.range N).map w).sum).filter (fun t => dp xs t == 1) =
      (List.range N).flatMap fun i => kids xs ((List.range i).map w).sum
  | 0, _ => by simp
  | N + 1, hN => by
    rw [sum_range_succ', List.range_add, List.filter_append, kids_cells h hL hc N (by omega), List.range_succ,
      List.flatMap_append, List.flatMap_singleton]
    congr 1
    have hE : ((List.range N).map w).sum + w N ≤ xs.length := by
      have := sum_range_add w (N + 1) (n - (N + 1)); rw [Nat.add_sub_cancel' hN, sum_range_succ'] at this; omega
    obtain ⟨hw0, hr0, hrs⟩ := hc N (by omega)
    have hrv : ((List.range N).map w).sum < xs.length := by omega
    refine sorted_ext ((List.pairwise_lt_range.map _ fun a b hab => by omega).filter _) (kids_sorted _ _) fun t => ?_
    rw [mem_kids h hrv, hrs, hr0]
    simp only [List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hd⟩
      refine ⟨by omega, hd, Nat.lt_of_le_of_ne (by omega) fun e => ?_, by omega⟩
      rw [← e, hr0] at hd; omega
    · rintro ⟨-, hd, h1, h2⟩
      exact ⟨⟨t - ((List.range N).map w).sum, by omega, by omega⟩, hd⟩

/-- **The cells of well-formed `fix F` rows, as `kid_end` reads them**: their widths `EN − SN` sum to `|xs|`, and each
is nonempty (`TreeOK` of no rows fails) with its root at depth 0 spanning it (`cell_root`). -/
theorem cellForest_cells {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i)
    (ht : ∀ i < n, TreeOK ar (rowSlice rs.toList (SN i) (EN i - SN i)))
    (hd : ∀ i < n, depthBadAt ar rs ds (ds[SN i]?.getD 0) (EN i - SN i) (SN i) [] = none) :
    DepthForest (cellForest ar rs ds n SN EN) ∧
    (cellForest ar rs ds n SN EN).length = ((List.range n).map fun j => EN j - SN j).sum ∧
    ∀ i < n, 0 < EN i - SN i ∧ EN i ≤ rs.size ∧
      dp (cellForest ar rs ds n SN EN) ((List.range i).map fun j => EN j - SN j).sum = 0 ∧
      size (cellForest ar rs ds n SN EN) ((List.range i).map fun j => EN j - SN j).sum = EN i - SN i := by
  have hF := cellForest_forest ar rs ds n SN EN ht hd
  have hne : ∀ i < n, 0 < EN i - SN i := fun i hi => Nat.pos_of_ne_zero fun e => by
    have := ht i hi; rw [e] at this; simp [rowSlice, TreeOK, treeNeed] at this
  refine ⟨hF, by rw [cellForest_length ar rs ds n SN EN hb, cellNodes_length], fun i hi => ?_⟩
  have hEN : EN i ≤ rs.size := by have := hb i hi; have := hne i hi; omega
  obtain ⟨v, -, rfl, -, h0, hs⟩ := cell_root ar rs ds n SN EN rfl hF hb ht hi (by have := hne i hi; omega)
  exact ⟨hne i hi, hEN, h0, hs⟩

/-- **A node's subtree is a cell of its own**: in the `cellForest` of well-formed cells, node `v`'s payload rows
`[cellRow v, cellRow v + size v)` lie in the payload, and `depthBadAt` from `d[cellRow v]` finds no node there: the
subtree's `depthRows` are its `cellForest` rows less `dp v` (`DepthForest.sub`). -/
theorem cellForest_sub {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i)
    (ht : ∀ i < n, TreeOK ar (rowSlice rs.toList (SN i) (EN i - SN i)))
    (hd : ∀ i < n, depthBadAt ar rs ds (ds[SN i]?.getD 0) (EN i - SN i) (SN i) [] = none)
    {v : Nat} (hv : v < (cellForest ar rs ds n SN EN).length) :
    cellRow n SN (fun j => EN j - SN j) v + size (cellForest ar rs ds n SN EN) v ≤ rs.size ∧
    depthBadAt ar rs ds (ds[cellRow n SN (fun j => EN j - SN j) v]?.getD 0) (size (cellForest ar rs ds n SN EN) v)
      (cellRow n SN (fun j => EN j - SN j) v) [] = none := by
  obtain ⟨hF, hL, hc⟩ := cellForest_cells ar rs ds n SN EN hb ht hd
  generalize hxs : cellForest ar rs ds n SN EN = xs at hF hL hc hv ⊢
  obtain ⟨i, hi, h1, h2⟩ := exists_run (fun j => EN j - SN j) n v (by omega)
  obtain ⟨u, rfl⟩ : ∃ u, v = ((List.range i).map fun j => EN j - SN j).sum + u :=
    ⟨v - ((List.range i).map fun j => EN j - SN j).sum, by omega⟩
  generalize hB : ((List.range i).map fun j => EN j - SN j).sum = B at h1 h2 hv ⊢
  obtain ⟨hw0, hEN, hr0, hrs⟩ := hc i hi
  rw [hB] at hr0 hrs
  have hcr : cellRow n SN (fun j => EN j - SN j) (B + u) = SN i + u := by
    rw [cellRow, ← hB, cellNodes_getD hi (by omega)]
  rw [hcr]
  obtain ⟨s1, s2, s3, s4⟩ := size_spec hv
  -- the subtree ends inside its cell: the next cell's root is at depth 0
  have hend : B + u + size xs (B + u) ≤ B + (EN i - SN i) := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have hn : i + 1 < n := by
      refine Nat.lt_of_not_le fun hn => ?_
      obtain rfl : n = i + 1 := by omega
      rw [sum_range_succ', hB] at hL; omega
    have := (hc (i + 1) hn).2.2.1; rw [sum_range_succ', hB] at this
    have := s3 _ (by omega) hlt; omega
  have hnn := depthBadAt_nonneg ar rs ds _ _ _ _ (hd i hi)
  -- entry `B + u'` of `xs` is the depth `ds[SN i + u'] - ds[SN i]` (a natural)
  have hent : ∀ u' < EN i - SN i, ∃ D : Nat, (ds[SN i + u']?.getD 0) - (ds[SN i]?.getD 0) = D ∧
      ∃ hr : SN i + u' < rs.size, xs.getD (B + u') (0, 0) = (D, ar rs[SN i + u']) := fun u' hu' => by
    obtain ⟨D, hD, -⟩ := hnn (SN i + u') (by omega) (by omega) (by omega)
    have e := cellForest_getD ar rs ds n SN EN hb hi hu' (by omega)
    rw [hxs, hB, hD, Int.toNat_natCast] at e
    exact ⟨D, hD, by omega, e⟩
  have hdp : ∀ u' < EN i - SN i, ∃ D : Nat, (ds[SN i + u']?.getD 0) - (ds[SN i]?.getD 0) = D ∧ dp xs (B + u') = D :=
    fun u' hu' => by
      obtain ⟨D, hD, _, he⟩ := hent u' hu'; exact ⟨D, hD, by rw [dp, he]⟩
  refine ⟨by omega, ?_⟩
  obtain ⟨D0, hD0, hd0⟩ := hdp u (by omega)
  obtain ⟨st, hrun, -⟩ := DepthForest.sub hF hv
  refine depthBadAt_of_run ar rs ds _ _ _ [] st (fun i' h1' h2' _ => ?_) ?_
  · obtain ⟨k, rfl⟩ : ∃ k, i' = SN i + u + k := ⟨i' - (SN i + u), by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    obtain ⟨Dk, hDk, hdk⟩ := hdp (u + k) (by omega)
    have := s3 (B + u + k) (by omega) (by omega)
    rw [show B + u + k = B + (u + k) by omega, hdk, hd0] at this
    rw [show SN i + u + k = SN i + (u + k) by omega]
    omega
  · have hl : depthRows ar ds (ds[SN i + u]?.getD 0) ((rs.toList.drop (SN i + u)).take (size xs (B + u))) (SN i + u) =
        ((xs.drop (B + u)).take (size xs (B + u))).map fun p => (p.1 - dp xs (B + u), p.2) := by
      apply List.ext_getElem
      · simp only [depthRows, List.length_map, List.length_zipIdx, List.length_take, List.length_drop,
          Array.length_toList]
        omega
      · intro k hk1 hk2
        simp only [depthRows, List.length_map, List.length_zipIdx, List.length_take, List.length_drop,
          Array.length_toList] at hk1 hk2
        obtain ⟨Dk, hDk, hr, he⟩ := hent (u + k) (by omega)
        have hxk : (xs.drop (B + u))[k]'(by simp; omega) = (Dk, ar rs[SN i + (u + k)]) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show B + (u + k) < xs.length by omega),
            Option.getD_some] at he
          simp only [List.getElem_drop, show B + u + k = B + (u + k) by omega]; exact he
        simp only [depthRows, List.getElem_map, List.getElem_zipIdx, List.getElem_take, hxk,
          List.getElem_drop, Array.getElem_toList, hd0]
        simp only [show SN i + u + k = SN i + (u + k) by omega]
        congr 1
        omega
    rw [hl]; exact hrun

/-- **The cells of a well-formed `fix F` side** over `SN = cellWord lo`, `EN = cellWord up`: bounds, words, each cell one
tree, and `depthBadAt` finding no node in it (`ValsB.WFOn`'s clauses with the slices as `rowSlice`). -/
theorem fix_cells {F : Lang.PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, f⟩ fun _ => True)
    (hm63 : m.toNat < 2 ^ 63) :
    (∀ i, cellWord lo i ≤ cellWord up i ∧ cellWord lo i < 2 ^ 63 ∧
      (cellWord up i ≤ m.toNat ∨ cellWord up i = cellWord lo i)) ∧
    (∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (cellWord lo i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (cellWord up i).toUInt64) ∧
    (∀ i < n.toNat, TreeOK F.Sh.2 (rowSlice (Lang.PF.rowsImpl f).toList (cellWord lo i) (cellWord up i - cellWord lo i))) ∧
    ∀ i < n.toNat, depthBadAt F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
      ((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[cellWord lo i]?.getD 0) (cellWord up i - cellWord lo i)
      (cellWord lo i) [] = none := by
  refine ⟨cell_bounds rfl rfl hm63 hwf, fun i hi => ?_, fun i hi => ?_, fun i hi => hwf.2.2.2.2.2.1 ⟨i, hi⟩ trivial⟩
  · have : 0 ≤ (lo.get ⟨i, hi⟩).toInt ∧ (lo.get ⟨i, hi⟩).toInt ≤ (up.get ⟨i, hi⟩).toInt ∧
        (up.get ⟨i, hi⟩).toInt ≤ (m.toNat : Int) := hwf.2.2.1 ⟨i, hi⟩ trivial
    exact ⟨cellWord_hse lo hi (by omega), cellWord_hse up hi (by omega)⟩
  · have := hwf.2.2.2.2.1 ⟨i, hi⟩ trivial
    rwa [sliceRows_rowSlice] at this

/-- **The words `Vals.alphaConvK` computes**: over the node rows `xs` (`cellForest`), the `K` children are the depth-1
nodes `ws` in order, and child `k` at node `x` has `lo = cellRow x`, `hi = cellRow x + size x`. -/
theorem alphaConvK_words {F : Lang.PF Obj true} {n m T K : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {xs : List (Nat × Nat)}
    {w G u b r dr db dn fl ws sh sc nxt P ge ce en clo sb chi : Enc}
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat
      (cellWord lo) (cellWord up))
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, f⟩ fun _ => True)
    (h64 : System.Platform.numBits = 64) (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hs : ((List.range n.toNat).map fun i => cellWord up i - cellWord lo i).sum < 2 ^ 63)
    (hw : colMap .sub n up.enc lo.enc = .ok w) (hex : expand n w = .ok (T, G, u)) (hT : ¬ 2 ^ 63 ≤ T.toNat + 1)
    (hgb : kgather T G n lo.enc = .ok b) (hr : colMap .add T b u = .ok r)
    (hdr : kgather T r m d.enc = .ok dr) (hdb : kgather T b m d.enc = .ok db) (hdn : colMap .sub T dr db = .ok dn)
    (hfl : colMap .first T dn dn .i64 .i64 [] [(.eq, 1)] = .ok fl) (hwh : whereCol T fl = .ok (K, ws))
    (hsh : shiftCol K 1 = .ok sh) (hsc : kscatter .last K .pos ws (K + 1) T.toUInt64 = .ok sc)
    (hnx : kgather K sh (K + 1) sc = .ok nxt) (hP : colPrefix .add n w = .ok P) (hge : kgather T G n P = .ok ge)
    (hce : kgather K ws T ge = .ok ce) (hen : colMap .min K nxt ce = .ok en) (hclo : kgather K ws T r = .ok clo)
    (hsb : colMap .sub K en ws = .ok sb) (hchi : colMap .add K clo sb = .ok chi) :
    T.toNat = xs.length ∧ K.toNat = ((List.range xs.length).filter fun t => dp xs t == 1).length ∧
    ∀ k < K.toNat, ∃ x, ((List.range xs.length).filter fun t => dp xs t == 1)[k]? = some x ∧
      (raw .i64 K clo)[k]?.getD 0 = (cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x).toUInt64 ∧
      (raw .i64 K chi)[k]?.getD 0 =
        (cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x + size xs x).toUInt64 := by
  obtain ⟨hb, hse, ht, hd⟩ := fix_cells hwf hm63
  have hsz : (Lang.PF.rowsImpl f).size = m.toNat := by rw [Lang.PF.rowsImpl_eq]; exact Array.size_ofFn
  have hb' : ∀ i < n.toNat, cellWord up i ≤ (Lang.PF.rowsImpl f).size ∨ cellWord up i = cellWord lo i :=
    fun i _ => by rw [hsz]; exact (hb i).2.2
  obtain ⟨-, hL, hc⟩ := cellForest_cells _ _ _ _ _ _ hb' ht hd
  rw [← hxs] at hL hc
  have hE : ∀ i, cellWord up i < 2 ^ 63 := fun i => by have := hb i; omega
  obtain ⟨hTn, hpro⟩ := levels_prologue hn63 hm63 hse hb hs hw hex hgb hr hdr hdb hdn
  have hlen := cellForest_length F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
    n.toNat (cellWord lo) (cellWord up) hb'
  rw [← hxs] at hlen
  have hTx : T.toNat = xs.length := by rw [hTn, hlen]
  have hU : (2 : Nat) ^ System.Platform.numBits = 2 ^ 64 := by rw [h64]
  -- the depth word of node `t`, and its flag `dp = 1`
  have hdn' : ∀ t < T.toNat, (raw .i64 T dn)[t]?.getD 0 = (dp xs t).toUInt64 ∧ dp xs t < 2 ^ 63 := fun t ht => by
    obtain ⟨h1, h2⟩ := fix_dn hwf hse hb hE t (by omega)
    rw [← hxs] at h1 h2
    exact ⟨by rw [(hpro t ht).2.2.2, h2]; rfl, h1⟩
  have hfl' : ∀ t < T.toNat, (raw .i64 T fl)[t]?.getD 0 = if dp xs t = 1 then 1 else 0 := fun t ht => by
    obtain ⟨v, hv, he⟩ := colMap_first_chain hfl t ht
    rw [(hdn' t ht).1] at hv
    simp only [chain, List.foldlM, Op.eval, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hv
    rw [he, Option.getD_some, if_neg (by decide), ← hv, Op.w]
    by_cases hD : dp xs t = 1
    · simp [hD]
    · have : ((1 : UInt64) == (dp xs t).toUInt64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro e
        have := congrArg UInt64.toNat e; rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := (hdn' t ht).2; omega)] at this
        simp at this; omega
      simp [this, hD]
  have hfb : ∀ t < T.toNat, (raw .i64 T fl)[t]?.getD 0 < 2 := fun t ht => by
    rw [hfl' t ht]; split <;> decide
  have hws := whereCol_spec hwh hfb
  have hWS : ((List.range T.toNat).filter fun t => (raw .i64 T fl)[t]?.getD 0 ≠ 0) =
      (List.range xs.length).filter fun t => dp xs t == 1 := by
    rw [hTx]; apply List.filter_congr; intro t htm; rw [List.mem_range] at htm
    rw [hfl' t (by omega)]; split <;> simp_all
  rw [hWS] at hws
  have hmem : ∀ x, x ∈ (List.range xs.length).filter (fun t => dp xs t == 1) ↔ x < xs.length ∧ dp xs x = 1 := by simp
  have hcc : ∀ i < n.toNat, 0 < cellWord up i - cellWord lo i ∧
      dp xs ((List.range i).map fun j => cellWord up j - cellWord lo j).sum = 0 ∧
      size xs ((List.range i).map fun j => cellWord up j - cellWord lo j).sum = cellWord up i - cellWord lo i :=
    fun i hi => ⟨(hc i hi).1, (hc i hi).2.2.1, (hc i hi).2.2.2⟩
  have hkne := fun k x (hx : ((List.range xs.length).filter fun t => dp xs t == 1)[k]? = some x) =>
    kid_next_end hL hcc hx
  generalize hW : ((List.range xs.length).filter fun t => dp xs t == 1) = WS at hws hmem hkne ⊢
  have hKs := whereCol_size hwh
  have hK : K.toNat = WS.length := by rw [← hws, List.length_map, Array.length_toList, hKs]
  have hKT : K.toNat ≤ T.toNat := by
    rw [hK, hTx, ← hW]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hwsk : ∀ k < K.toNat, ∃ x, WS[k]? = some x ∧ (raw .i64 K ws)[k]?.getD 0 = x.toUInt64 := fun k hk => by
    have e := congrArg (·[k]?) hws
    simp only [List.getElem?_map, Array.getElem?_toList] at e
    rcases hy : (raw .i64 K ws)[k]? with _ | y
    · rw [Array.getElem?_eq_none_iff] at hy; omega
    · rw [hy] at e; exact ⟨y.toNat, e.symm, by simp⟩
  refine ⟨hTx, hK, fun k hk => ?_⟩
  obtain ⟨x, hx, hwx⟩ := hwsk k hk
  have hxm := (hmem x).1 (List.mem_of_getElem? hx)
  have hxT : x < T.toNat := by omega
  have hwxn : ((raw .i64 K ws)[k]?.getD 0).toNat = x := by rw [hwx, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  -- `nxt[k]`: the next child's start, `T` past the last
  obtain ⟨hps, -, hsw⟩ := kscatter_words hsc (whereCol_closed hwh).2
  obtain ⟨-, hfill, hlast⟩ := (scatterWords_spec _ _ _ _).2 _ hsw
  have hK1 : (K + 1).toNat = K.toNat + 1 := by
    rw [USize.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; simp
  have hix : ∀ q < K.toNat, ixAt (raw .i64 K .pos) q = q := fun q hq => by
    rw [ixAt, raw_pos_word hq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  have hscw : ∀ q < K.toNat + 1, (raw .i64 (K + 1) sc)[q]?.getD 0 = (WS[q]?.getD xs.length).toUInt64 := fun q hq => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hq | rfl
    · have := hlast q (by omega) fun q' h1 h2 => by rw [hix q' (by omega), hix q hq]; omega
      rw [hix q hq] at this; rw [this, Option.getD_some]
      obtain ⟨y, hy, hwy⟩ := hwsk q hq
      rw [hwy, hy, Option.getD_some]
    · have := hfill K.toNat (by rw [hK1]; omega) fun q' hq' => by rw [hix q' (by omega)]; omega
      rw [this, Option.getD_some, List.getElem?_eq_none (by omega), Option.getD_none, ← hTx]
      apply UInt64.toNat_inj.1; simp
  have hnxk : (raw .i64 K nxt)[k]?.getD 0 = (WS[k + 1]?.getD xs.length).toUInt64 := by
    obtain ⟨-, e⟩ := kgather_word hnx (Verify.kscatter_plain hsc (whereCol_closed hwh).2) k hk
    rw [e, shiftCol_raw hsh k hk, show (k.toUInt64 + 1).toNat = k + 1 by
      rw [← UInt64.ofNat_one, ← UInt64.ofNat_add, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]]
    exact hscw (k + 1) (by omega)
  -- `ce[k]`: the end of the child's cell
  have hww : ∀ g < n.toNat, (raw .i64 n w)[g]?.getD 0 = (cellWord up g - cellWord lo g).toUInt64 := fun g hg =>
    (cellSpan_width (m := m) hse hb hw g hg).1
  obtain ⟨-, hrun⟩ := expand_spec hex (fun j => cellWord up j - cellWord lo j) hww hs hn63
  have hPw := colPrefix_add_sum hP (fun j => cellWord up j - cellWord lo j) hww
  obtain ⟨i, hi, h1, h2, hmin⟩ := hkne k x hx
  have hcell : ((List.range i).map fun j => cellWord up j - cellWord lo j).sum + (cellWord up i - cellWord lo i) ≤
      xs.length := by
    have := sum_range_add (fun j => cellWord up j - cellWord lo j) (i + 1) (n.toNat - (i + 1))
    rw [Nat.add_sub_cancel' hi, sum_range_succ'] at this; omega
  have hcek : (raw .i64 K ce)[k]?.getD 0 = (((List.range i).map fun j => cellWord up j - cellWord lo j).sum +
      (cellWord up i - cellWord lo i)).toUInt64 := by
    obtain ⟨-, e1⟩ := kgather_word hce (kgather_noNul hge (colPrefix_closed hP).2.2) k hk
    obtain ⟨-, e2⟩ := kgather_word hge (colPrefix_closed hP).2.2 x hxT
    obtain ⟨hG, -⟩ := hrun i hi x (by omega) (by omega)
    rw [e1, hwxn, e2, hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), hPw i hi, sum_range_succ']
  have hsize := size_spec hxm.1
  have hWk1 : WS[k + 1]?.getD xs.length ≤ xs.length := by
    rcases hy : WS[k + 1]? with _ | y
    · simp
    · have := (hmem y).1 (List.mem_of_getElem? hy); simp; omega
  have henk : (raw .i64 K en)[k]?.getD 0 = (x + size xs x).toUInt64 := by
    have hnxN := kgather_noNul hnx (Verify.kscatter_plain hsc (whereCol_closed hwh).2)
    have hceN := kgather_noNul hce (kgather_noNul hge (colPrefix_closed hP).2.2)
    have e := (colMap_raw hen (hF := Or.inr fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)).2.2.2 k hk
    rw [hnxk, hcek, eval_min_nat (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega)
      (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at e
    rw [← Except.ok.inj e, ← hmin]
    split <;> rename_i hlt <;> congr 1 <;> omega
  have hrN := (colMap_closed (by lockstep) hr).2.2
  have hclok : (raw .i64 K clo)[k]?.getD 0 =
      (cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x).toUInt64 := by
    obtain ⟨-, e⟩ := kgather_word hclo hrN k hk
    rw [e, hwxn, (hpro x hxT).2.2.1]; rfl
  refine ⟨x, hx, hclok, ?_⟩
  have es := (colMap_raw hsb).2.2.2 k hk
  rw [henk, hwx] at es; simp only [Op.eval, Except.ok.injEq] at es
  rw [← UInt64.ofNat_sub (by omega), Nat.add_sub_cancel_left] at es
  have ec := (colMap_raw hchi).2.2.2 k hk
  rw [hclok, ← es] at ec
  simp only [Op.eval, Except.ok.injEq] at ec
  rw [← ec, ← UInt64.ofNat_add]

/-- **`Vals.alphaConvK` is `α°` row by row**: a well-formed side whose row `i` is the `e` with `α(e) = X[i]`. -/
theorem Vals.alphaConvK_spec {F : Lang.PF Obj true} {n : USize} {X : Vals (.fix F) n}
    {Y : Vals (F.app fun _ => .fix F) n} (h : Vals.alphaConvK X = .ok Y) (hX : Vals.WF X)
    (h64 : System.Platform.numBits = 64) :
    Vals.WF Y ∧ ∀ i (e : F.El (Obj.fix F).El), F.alpha e = ValsB.row X i → ValsB.row Y i = F.toEl e := by
  obtain ⟨m, lo, up, d, f⟩ := X
  simp only [Vals.alphaConvK, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, hcs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h
  dsimp only at h
  split at h; · cases h
  rename_i hT
  rw [Except.bind_eq_ok'] at h; obtain ⟨b, hgb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨r, hr, h⟩ := h
  replace hr := colArr_ok hr
  rw [Except.bind_eq_ok'] at h; obtain ⟨dr, hdr, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨db, hdb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨dn, hdn, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨fl, hfl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨K, ws⟩, hwh, h⟩ := h
  dsimp only at h
  split at h; · cases h
  rename_i hpl
  rw [Except.bind_eq_ok'] at h; obtain ⟨sh, hsh, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sc, hsc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨nxt, hnx, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨P, hP, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ge, hge, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ce, hce, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨en, hen, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨A1, hclo, h⟩ := h
  have vA1 := ColB.valid_gathered (o := false) hclo
  replace hclo : kgather K ws T r.enc = .ok A1.enc := by
    unfold Arr.gather at hclo; split at hclo
    · cases hclo; rename_i ho; exact ho
    · cases hclo
  rw [Except.bind_eq_ok'] at h; obtain ⟨sb, hsb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨A2, hchi, h⟩ := h
  replace hchi := colArr_ok hchi
  have vA2 := colMap_valid hchi
  rw [Except.bind_eq_ok'] at h; obtain ⟨g, hg, h⟩ := h
  obtain ⟨hn63, hm63, hs⟩ := Tab.cataSizes_ok hcs
  obtain ⟨hb, hse, ht, hd⟩ := fix_cells hX hm63
  have hsz : (Lang.PF.rowsImpl f).size = m.toNat := by rw [Lang.PF.rowsImpl_eq]; exact Array.size_ofFn
  have hb' : ∀ i < n.toNat, cellWord up i ≤ (Lang.PF.rowsImpl f).size ∨ cellWord up i = cellWord lo i :=
    fun i _ => by rw [hsz]; exact (hb i).2.2
  have hsub := fun v => cellForest_sub _ _ _ _ _ _ hb' ht hd (v := v)
  obtain ⟨hF, hL, hc⟩ := cellForest_cells _ _ _ _ _ _ hb' ht hd
  generalize hxs : cellForest F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat
    (cellWord lo) (cellWord up) = xs at hsub hF hL hc
  obtain ⟨hTx, hK, hkw⟩ := alphaConvK_words hxs.symm hX h64 hn63 hm63 hs hw hex hT hgb hr hdr hdb hdn hfl hwh hsh hsc
    hnx hP hge hce hen hclo hsb hchi
  have hsl := forest_slices _ _ _ _ _ _ hxs.symm hF hb' ht
  have hcc : ∀ i < n.toNat, 0 < cellWord up i - cellWord lo i ∧
      dp xs ((List.range i).map fun j => cellWord up j - cellWord lo j).sum = 0 ∧
      size xs ((List.range i).map fun j => cellWord up j - cellWord lo j).sum = cellWord up i - cellWord lo i :=
    fun i hi => ⟨(hc i hi).1, (hc i hi).2.2.1, (hc i hi).2.2.2⟩
  have hWS : (List.range xs.length).filter (fun t => dp xs t == 1) =
      ((List.range n.toNat).map fun i => kids xs ((List.range i).map fun j => cellWord up j - cellWord lo j).sum).flatten := by
    rw [← List.flatMap_def]; conv => lhs; rw [hL]
    exact kids_cells hF hL hcc n.toNat (Nat.le_refl _)
  -- child `k`: the node `x` it is, its words and its slice's facts
  have hch : ∀ k : Fin K.toNat, ∃ x, ((List.range xs.length).filter fun t => dp xs t == 1)[k.1]? = some x ∧
      x < xs.length ∧ (raw .i64 K A1.enc)[k.1]?.getD 0 = (cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x).toUInt64 ∧
      (raw .i64 K A2.enc)[k.1]?.getD 0 =
        (cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x + size xs x).toUInt64 ∧
      cellWord A1 k.1 = cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x ∧
      cellWord A2 k.1 = cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x + size xs x ∧
      cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) x + size xs x ≤ m.toNat := fun k => by
    obtain ⟨x, hx, w1, w2⟩ := hkw k.1 k.2
    have hxl : x < xs.length := by have := List.mem_of_getElem? hx; simp at this; omega
    have hle := (hsub x hxl).1; rw [hsz] at hle
    exact ⟨x, hx, hxl, w1, w2, cellLo_eq A1 k.2 (by omega) w1, cellLo_eq A2 k.2 (by omega) w2, hle⟩
  have wC : Vals.WF (A := .fix F) (n := K) ⟨m, A1, A2, d, f⟩ := by
    refine ⟨trivial, trivial, fun k _ => ?_, hX.2.2.2.1, fun k _ => ?_, fun k _ => ?_, vA1, vA2⟩
    · obtain ⟨x, -, -, w1, w2, -, -, hle⟩ := hch k
      show 0 ≤ (Arr.get A1 k).toInt ∧ (Arr.get A1 k).toInt ≤ (Arr.get A2 k).toInt ∧ (Arr.get A2 k).toInt ≤ (m.toNat : Int)
      rw [Arr.get_i64, Arr.get_i64, w1, w2, toInt64_toInt_nat (by omega), toInt64_toInt_nat (by omega)]
      omega
    · obtain ⟨x, -, hxl, -, -, c1, c2, -⟩ := hch k
      rw [sliceRows_rowSlice, c1, c2, Nat.add_sub_cancel_left]
      obtain ⟨_, -, -, hT', -⟩ := hsl x hxl
      exact hT'
    · obtain ⟨x, -, hxl, -, -, c1, c2, -⟩ := hch k
      have c1' : ((ColB.rowsImpl (o := false) A1)[k.1]?.getD 0).toInt.toNat = _ := c1
      have c2' : ((ColB.rowsImpl (o := false) A2)[k.1]?.getD 0).toInt.toNat = _ := c2
      rw [c1', c2', Nat.add_sub_cancel_left]
      exact (hsub x hxl).2
  -- cell `i`'s root: its shape row is `S'`'s row `i`, its children the `kids` of node `B i`
  have hcell : ∀ i : Fin n.toNat,
      (kids xs ((List.range i.1).map fun j => cellWord up j - cellWord lo j).sum).length =
        F.Sh.2 (Lang.PF.row (Lang.PF.ofV g) i) ∧
      rowSlice (Lang.PF.rowsImpl f).toList (cellWord lo i.1) (cellWord up i.1 - cellWord lo i.1) =
        Lang.PF.row (Lang.PF.ofV g) i :: ((kids xs ((List.range i.1).map fun j => cellWord up j - cellWord lo j).sum).map
          fun c => rowSlice (Lang.PF.rowsImpl f).toList
            (cellRow n.toNat (cellWord lo) (fun j => cellWord up j - cellWord lo j) c) (size xs c)).flatten := fun i => by
    obtain ⟨v, hv, hvB, hcr, -, hszv⟩ :=
      cell_root _ _ _ _ _ _ hxs.symm hF hb' ht i.2 (by have := (hc i.1 i.2).1; omega)
    obtain ⟨r', hr', hkl, -, hsle⟩ := hsl v hv
    obtain ⟨j, hj, he⟩ := ValsB.gather_row _ hg i
    have hjv : j.1 = cellWord lo i.1 := by
      rw [← hj]; exact (congrArg UInt64.toNat (hse i.1 i.2).1).trans (UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := (hb i.1).2.1; omega))
    have hrow : Lang.PF.row (Lang.PF.ofV g) i = r' := by
      rw [Lang.PF.ofV_row, he, Lang.PF.toV_row]
      rw [hcr, ← hjv] at hr'
      have : (Lang.PF.rowsImpl f).toList[j.1]? = some (Lang.PF.row f j) := by simp [Lang.PF.rowsImpl_eq]
      exact Option.some.inj (this.symm.trans hr')
    rw [hcr, hszv] at hsle
    rw [hrow, ← hvB]; exact ⟨hkl, hsle⟩
  have hsumB : ∀ N ≤ n.toNat, ((List.range N).map (Lang.PF.cntAt (Lang.PF.ofV g))).sum =
      ((List.range N).map fun i => (kids xs ((List.range i).map fun j => cellWord up j - cellWord lo j).sum).length).sum :=
    fun N hN => by
      congr 1; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
      rw [Lang.PF.cntAt, dif_pos (by omega)]; exact (hcell ⟨j, by omega⟩).1.symm
  have hsum : ((List.range n.toNat).map (Lang.PF.cntAt (Lang.PF.ofV g))).sum = K.toNat := by
    rw [hsumB _ (Nat.le_refl _), hK, hWS, List.length_flatten, List.map_map]; rfl
  refine ⟨Tab.rollF_wf _ _ _ h wC (shapeGather_wf hg hX.2.2.2.1) (by omega) (by omega) h64, fun i e he => ?_⟩
  rw [Tab.rollF_row _ _ _ h wC (by omega) h64 i]
  congr 1
  apply F.alpha_injective
  rw [he]
  apply Subtype.ext
  obtain ⟨hkl, hsle⟩ := hcell i
  have hti : TreeOK F.Sh.2 (sliceRows lo up i (Lang.PF.row f)) := hX.2.2.2.2.1 i trivial
  simp only [ValsB.row, Obj.treeOf, dif_pos hti, Lang.PF.alpha, Lang.PF.split_join]
  rw [sliceRows_rowSlice, hsle]
  congr 2
  have ha := hsumB i.1 (by omega)
  generalize ((List.range i.1).map (Lang.PF.cntAt (Lang.PF.ofV g))).sum = a at ha ⊢
  rw [← hkl]
  apply List.ext_getElem
  · rw [List.length_map, List.length_map]; exact Vals.rowsAt_length _ _ _
  · intro j h1 h2
    simp only [List.length_map] at h2
    have hwj : ((List.range xs.length).filter fun t => dp xs t == 1)[a + j]? =
        (kids xs ((List.range i.1).map fun j => cellWord up j - cellWord lo j).sum)[j]? := by
      rw [ha, hWS]
      exact getElem?_flatten_runs (fun i => kids xs ((List.range i).map fun j => cellWord up j - cellWord lo j).sum)
        _ _ _ i.2 h2
    rw [List.getElem?_eq_getElem h2] at hwj
    have hlt : a + j < K.toNat := by have := (List.getElem?_eq_some_iff.1 hwj).1; omega
    obtain ⟨x, hx, -, -, -, c1, c2, -⟩ := hch ⟨a + j, hlt⟩
    rw [hwj, Option.some.injEq] at hx
    simp only [List.getElem_map, Vals.rowsAt, List.getElem_range, hlt, ↓reduceDIte]
    simp only [ValsB.row, Obj.treeOf, dif_pos (wC.2.2.2.2.1 ⟨a + j, hlt⟩ trivial)]
    rw [sliceRows_rowSlice, c1, c2, Nat.add_sub_cancel_left, hx]

/-- **`Vals.alphaConv` is `α°` row by row**, whichever path it takes (`Vals.alphaConv1_spec`, `Vals.alphaConvK_spec`). -/
theorem Vals.alphaConv_spec {F : Lang.PF Obj true} {n : USize} {X : Vals (.fix F) n}
    {Y : Vals (F.app fun _ => .fix F) n} (h : Vals.alphaConv X = .ok Y) (hX : Vals.WF X) :
    Vals.WF Y ∧ ∀ i (e : F.El (Obj.fix F).El), F.alpha e = ValsB.row X i → ValsB.row Y i = F.toEl e := by
  unfold Vals.alphaConv at h
  split at h
  · exact Vals.alphaConv1_spec h hX
  · split at h
    · exact Vals.alphaConvK_spec h hX ‹_›
    · cases h

/-- **`Tab.alphaConv X` denotes `α°` on the trees `X`**: a tree of `X` beside the `F(fix F)` value `α` takes to it
(`Vals.alphaConv_spec`, `Tab.canon_holds`; every tree is some `α(e)`, `PF.alpha_surjective`). -/
theorem Tab.alphaConv_holds {F : Lang.PF Obj true} {n : USize} {X : Vals (.fix F) n}
    {T : Tab (.fix F) (F.app fun _ => .fix F)} (h : Tab.alphaConv X = .ok T) (hX : Vals.WF X)
    (t : (Obj.fix F).El) (x : (F.app fun _ => Obj.fix F).El) :
    T.Holds t x ↔ (∃ i, ValsB.row X i = t) ∧ F.alphaDen x t := by
  simp only [Tab.alphaConv, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y, hY, h⟩ := h
  obtain ⟨wY, rY⟩ := Vals.alphaConv_spec hY hX
  obtain rfl := Except.ok.inj h
  simp only [Tab.Holds, Lang.PF.alphaDen, flip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨e, he⟩ := F.alpha_surjective (ValsB.row X i)
    exact ⟨⟨i, rfl⟩, e, rY i e he, he.symm⟩
  · rintro ⟨⟨i, rfl⟩, e, rfl, he⟩
    exact ⟨i, rfl, rY i e he.symm⟩

/-- **`Tab.alphaConv` keeps `Tab.WF`** (`Vals.alphaConv_spec`, `Tab.canon_wf`). -/
theorem Tab.alphaConv_wf {F : Lang.PF Obj true} {n : USize} {X : Vals (.fix F) n}
    {T : Tab (.fix F) (F.app fun _ => .fix F)} (h : Tab.alphaConv X = .ok T) (hX : Vals.WF X) : Tab.WF T := by
  simp only [Tab.alphaConv, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y, hY, h⟩ := h
  obtain rfl := Except.ok.inj h; exact ⟨hX, (Vals.alphaConv_spec hY hX).1⟩

end Rel
