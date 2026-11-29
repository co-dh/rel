module

public import Rel.RepCata
public import Rel.RepWhere

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.levels` (`Rel/Run/Cata.lean`) against the level structure of its cells' preorder forest (`levels_parents`,
`Rel/RepCata.lean`): one lemma per kernel step. -/

namespace Rel
open Rel.Kernel Rel.Verify Enc Rel.Rep

/-- The nodes of the cells `[SN i, SN i + wN i)`, cell after cell, each as (its cell's root row, its own row): the
positions `Tab.levels`'s EXPAND lays out. -/
def cellNodes (n : Nat) (SN wN : Nat → Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range (wN i)).map fun u => (SN i, SN i + u)

theorem cellNodes_length (n : Nat) (SN wN : Nat → Nat) :
    (cellNodes n SN wN).length = ((List.range n).map wN).sum := by
  simp [cellNodes, List.length_flatMap]

/-- Node `u` of cell `i` sits at `Σ_{<i} wN + u`. -/
theorem cellNodes_getD {n : Nat} {SN wN : Nat → Nat} {i u : Nat} (hi : i < n) (hu : u < wN i) :
    (cellNodes n SN wN).getD (((List.range i).map wN).sum + u) (0, 0) = (SN i, SN i + u) := by
  have := getElem?_flatten_runs (fun i => (List.range (wN i)).map fun u => (SN i, SN i + u)) n i u hi (by simpa using hu)
  simp only [List.length_map, List.length_range] at this
  rw [List.getD_eq_getElem?_getD, cellNodes, List.flatMap_def, this]
  simp [hu]

/-- Every position below the total width lies in one run. -/
theorem exists_run (wN : Nat → Nat) : ∀ (n t : Nat), t < ((List.range n).map wN).sum →
    ∃ i < n, ((List.range i).map wN).sum ≤ t ∧ t < ((List.range i).map wN).sum + wN i
  | 0, t, h => by simp at h
  | n + 1, t, h => by
    rw [sum_range_succ'] at h
    by_cases c : t < ((List.range n).map wN).sum
    · obtain ⟨i, hi, h1, h2⟩ := exists_run wN n t c; exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, h⟩

/-- **`Tab.levels`'s prologue**: over cells `[SN i, EN i)` (`cellSpan_spec`) of total width below `2^63`, the EXPAND
positions are `cellNodes`: `T` of them, position `t` reads its own payload row in `r` and, in `dn`, the word
`d[row] - d[root]`. -/
theorem levels_prologue {n m T : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {w G u b r dr db dn : Enc}
    {SN EN : Nat → Nat} (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hse : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64)
    (hb : ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i))
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hw : colMap .sub n up.enc lo.enc = .ok w) (hex : expand n w = .ok (T, G, u))
    (hgb : kgather T G n lo.enc = .ok b) (hr : colMap .add T b u = .ok r)
    (hdr : kgather T r m d.enc = .ok dr) (hdb : kgather T b m d.enc = .ok db) (hdn : colMap .sub T dr db = .ok dn) :
    T.toNat = (cellNodes n.toNat SN fun i => EN i - SN i).length ∧ ∀ t < T.toNat,
      ((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).2 < m.toNat ∧
      ((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).1 < m.toNat ∧
      (raw .i64 T r)[t]?.getD 0 = ((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).2.toUInt64 ∧
      (raw .i64 T dn)[t]?.getD 0 =
        (raw .i64 m d.enc)[((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).2]?.getD 0 -
          (raw .i64 m d.enc)[((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).1]?.getD 0 := by
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ i, F i = EN i - SN i := ⟨_, fun _ => rfl⟩
  have hwF : (fun i => EN i - SN i) = wN := funext fun i => (hwN i).symm
  rw [hwF] at hs ⊢
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64 := fun i hi => by
    rw [hwN]; exact (cellSpan_width (m := m) (s := lo) (e := up) hse hb hw i hi).1
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hs hn63
  refine ⟨by rw [hTn, cellNodes_length], fun t ht => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := exists_run wN n.toNat t (by omega)
  obtain ⟨v, rfl⟩ : ∃ v, t = ((List.range i).map wN).sum + v := ⟨t - ((List.range i).map wN).sum, by omega⟩
  have hv : v < wN i := by omega
  rw [cellNodes_getD hi hv]
  have hEm : SN i + v < m.toNat := by have := hb i; rw [hwN] at hv; omega
  have hSm : SN i < m.toNat := by omega
  obtain ⟨hG, hu⟩ := hrun i hi _ h1 h2
  have hbt := (kgather_word hgb lo.plain _ ht).2
  rw [hG, toNat_toUInt64 (by omega), (hse i hi).1] at hbt
  have es := (colMap_raw hr).2.2.2 _ ht
  rw [hbt, hu] at es
  simp only [Op.eval, Except.ok.injEq] at es
  have hrt : (raw .i64 T r)[((List.range i).map wN).sum + v]?.getD 0 = (SN i + v).toUInt64 := by
    rw [← es, ← UInt64.ofNat_add, Nat.add_sub_cancel_left]
  refine ⟨hEm, hSm, hrt, ?_⟩
  have ed := (colMap_raw hdn).2.2.2 _ ht
  rw [(kgather_word hdr d.plain _ ht).2, (kgather_word hdb d.plain _ ht).2, hrt, hbt,
    toNat_toUInt64 (by omega), toNat_toUInt64 (by omega)] at ed
  simp only [Op.eval, Except.ok.injEq] at ed
  exact ed.symm

/-- **A stable grade by `key` keeps each key class in index order**: the class `k` read through the grade is the
class read in place (`levelOf` is the latter when `key` is a node's depth). -/
theorem grade_filter {g : List Nat} {N : Nat} {le : Nat → Nat → Bool} (key : Nat → Nat)
    (hle : ∀ i j, le i j = true ↔ key i ≤ key j) (hp : g.Perm (List.range N))
    (hs : g.Pairwise fun i j => le i j = true ∧ (le j i = true → i < j)) (k : Nat) :
    g.filter (key · == k) = (List.range N).filter (key · == k) := by
  apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega) _
    (List.pairwise_lt_range.filter _) (hp.filter _)
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) (hs.filter _)
  simp only [List.mem_filter, beq_iff_eq] at ha hb
  exact h.2 ((hle b a).2 (by omega))

/-- Positions of a list holding `k` under `key`, mapped through the list, are its elements holding `k`. -/
theorem filter_positions (g : List Nat) (key : Nat → Nat) (k : Nat) :
    ((List.range g.length).filter fun t => key (g.getD t 0) == k).map (g.getD · 0) = g.filter (key · == k) := by
  have hg : (List.range g.length).map (g.getD · 0) = g :=
    List.ext_getElem (by simp) fun t h1 h2 => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv => rhs; rw [← hg]
  rw [List.filter_map]; rfl

theorem dropZ_len : ∀ st : List Nat, (st.dropWhile (· == 0)).length ≤ st.length
  | [] => by simp
  | a :: t => by simp only [List.dropWhile_cons]; split <;> simp <;> have := dropZ_len t <;> omega

/-- **`depthBadAt` that finds no node reads depths as nonnegative counts**: row `i` of the scanned span has
`ds[i] - base = D` for a natural `D`, at most the stack's length plus the rows passed since `j`. -/
theorem depthBadAt_nonneg {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (base : Int) :
    ∀ fuel j st, depthBadAt ar rs ds base fuel j st = none → ∀ i, j ≤ i → i < j + fuel → i < rs.size →
      ∃ D : Nat, (ds[i]?.getD 0) - base = D ∧ D ≤ st.length + (i - j)
  | 0, j, st, _, i, h1, h2, _ => by omega
  | fuel + 1, j, st, h, i, h1, h2, h3 => by
    have hj : j < rs.size := by omega
    simp only [depthBadAt, hj, ↓reduceDIte] at h
    have hl := dropZ_len st
    by_cases he : (ds[j]?.getD 0 - base == ((st.dropWhile (· == 0)).length : Int)) = true
    · simp only [he, if_true] at h
      simp only [beq_iff_eq] at he
      by_cases hij : i = j
      · subst hij; exact ⟨_, he, by omega⟩
      · obtain ⟨D, hD, hD2⟩ := depthBadAt_nonneg ar rs ds base fuel (j + 1) _ h i (by omega) (by omega) h3
        refine ⟨D, hD, ?_⟩
        rcases hS : st.dropWhile (· == 0) with _ | ⟨k, r⟩ <;> simp only [hS, List.length_cons, List.length_nil] at hD2 hl <;> omega
    · simp only [he] at h; cases h

/-- Words whose Int64 values differ by the natural `D < 2^63` subtract (as words) to `D`. -/
theorem word_diff (x y : UInt64) (D : Nat) (hD : D < 2 ^ 63) (h : x.toInt64.toInt - y.toInt64.toInt = (D : Int)) :
    x - y = D.toUInt64 := by
  unfold Int64.toInt BitVec.toInt at h
  have e1 : x.toInt64.toBitVec.toNat = x.toNat := rfl
  have e2 : y.toInt64.toBitVec.toNat = y.toNat := rfl
  rw [e1, e2] at h
  apply UInt64.toNat_inj.1
  have hDn : D.toUInt64.toNat = D := by simp [Nat.toUInt64]; omega
  rw [UInt64.toNat_sub, hDn]
  have := x.toNat_lt; have := y.toNat_lt
  split at h <;> split at h <;> omega

/-- `treeCheck`'s `ds`: its entry `j` is row `j` of `d`. -/
theorem ofFn_ds {m : USize} (d : Arr .i64 m) (j : Nat) (hj : j < m.toNat) :
    (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[j]?.getD 0 = (d.get ⟨j, hj⟩).toInt := by
  simp [hj]

/-- **The `dn` word is the depth** (step c6.1): in a cell `[a, a + w)` that `depthBadAt` passes, row `a + u`'s word
`d[a + u] - d[a]` is its depth `(ds[a + u] - ds[a]).toNat` (what `depthRows` reads), a natural below `2^63`. -/
theorem dn_depth {α : Type} {m : USize} (d : Arr .i64 m) (ar : α → Nat) (rs : Array α) {a w u : Nat}
    (hw : w < 2 ^ 63) (hu : u < w) (ha : a < m.toNat) (hau : a + u < m.toNat) (hrs : a + u < rs.size)
    (hbad : depthBadAt ar rs (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
      ((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[a]?.getD 0) w a [] = none) :
    (raw .i64 m d.enc)[a + u]?.getD 0 - (raw .i64 m d.enc)[a]?.getD 0 =
      ((((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[a + u]?.getD 0) -
        ((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[a]?.getD 0)).toNat).toUInt64 := by
  obtain ⟨D, hD, hD2⟩ := depthBadAt_nonneg ar rs _ _ w a [] hbad (a + u) (by omega) (by omega) hrs
  rw [hD, Int.toNat_natCast]
  rw [ofFn_ds d _ hau, ofFn_ds d _ ha] at hD
  rw [Arr.get_i64, Arr.get_i64] at hD
  exact word_diff _ _ D (by simp at hD2; omega) hD

end Rel
