module

public import Rel.RepCata
public import Rel.RepTree
public import Rel.RepWhere
public import Rel.RepSeen
public import Rel.RepMerge
public import Rel.Lang.GenKFold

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
    (hle : ∀ i < N, ∀ j < N, le i j = true ↔ key i ≤ key j) (hp : g.Perm (List.range N))
    (hs : g.Pairwise fun i j => le i j = true ∧ (le j i = true → i < j)) (k : Nat) :
    g.filter (key · == k) = (List.range N).filter (key · == k) := by
  apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega) _
    (List.pairwise_lt_range.filter _) (hp.filter _)
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) (hs.filter _)
  simp only [List.mem_filter, beq_iff_eq, hp.mem_iff, List.mem_range] at ha hb
  exact h.2 ((hle b hb.1 a ha.1).2 (by omega))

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

/-- The `kasc` key of a depth: the order code of its word. -/
def depKey (a : Nat) : List UInt64 := [ordCode 8 false true a.toUInt64]

theorem depKey_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : depKey a = depKey b ↔ a = b := by
  have h1 := Lang.ordCode_i64_nonneg ha
  have h2 := Lang.ordCode_i64_nonneg hb
  simp only [depKey, List.cons.injEq, and_true]
  constructor
  · intro h; have := congrArg UInt64.toNat h; omega
  · rintro rfl; rfl

/-- A null-free `i64` key column is its words' order codes. -/
theorem ascKeys_i64 (T : USize) {dn : Enc} (hn : hasNul dn = false) :
    ascKeys T [(.atom .i64, dn)] = [(raw .i64 T dn).map (ordCode 8 false true)] := by
  simp [ascKeys, ascKey, nulCodes, nulWords, hn, ascOrd, ascLayout, orderKind]
  intro a _; rfl

/-- Row `i` of the code column of depths `dep` is `depKey (dep i)`. -/
theorem dn_code {T : USize} {dn : Enc} {dep : Nat → Nat} (hs : (raw .i64 T dn).size = T.toNat)
    (hd : ∀ t < T.toNat, (raw .i64 T dn)[t]?.getD 0 = (dep t).toUInt64) {i : Nat} (hi : i < T.toNat) :
    ((raw .i64 T dn).map (ordCode 8 false true))[i]?.getD 0 = ordCode 8 false true (dep i).toUInt64 := by
  have h := hd i hi
  rw [Array.getElem?_eq_getElem (by omega), Option.getD_some] at h
  rw [Array.getElem?_map, Array.getElem?_eq_getElem (by omega)]
  simp [h]

/-- On depths below `2^63`, `lexLe` of the code column is the order of the depths. -/
theorem dn_lexLe {T : USize} {dn : Enc} {dep : Nat → Nat} (hs : (raw .i64 T dn).size = T.toNat)
    (hd : ∀ t < T.toNat, (raw .i64 T dn)[t]?.getD 0 = (dep t).toUInt64) (h63 : ∀ t < T.toNat, dep t < 2 ^ 63)
    {i j : Nat} (hi : i < T.toNat) (hj : j < T.toNat) :
    lexLe [(raw .i64 T dn).map (ordCode 8 false true)] i j = true ↔ dep i ≤ dep j := by
  have h1 := Lang.ordCode_i64_nonneg (h63 i hi)
  have h2 := Lang.ordCode_i64_nonneg (h63 j hj)
  simp only [lexLe, dn_code hs hd hi, dn_code hs hd hj, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro (h | h)
    · have := UInt64.lt_iff_toNat_lt.1 h; omega
    · have := congrArg UInt64.toNat h; omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Or.inl (UInt64.lt_iff_toNat_lt.2 (by omega))
    · exact Or.inr (by rw [h])

/-- **The kasc step of `Tab.levels`** (c6.2): sorting the nodes by their depths `dep` (the `dn` words) answers one sorted
column `dv` and a grade `g` that is a permutation of the nodes, keeps each depth's nodes in node order (`grade_filter`),
puts the depths in order, and sorted row `q` has the key `depKey (dep g[q])` (what `kseen` reads). -/
theorem levels_kasc {T : USize} {dr db dn : Enc} {dep : Nat → Nat} (hdn : colMap .sub T dr db = .ok dn)
    (hd : ∀ t < T.toNat, (raw .i64 T dn)[t]?.getD 0 = (dep t).toUInt64) (h63 : ∀ t < T.toNat, dep t < 2 ^ 63)
    {vs : List Enc} {p : Enc} (ha : kasc T [(.atom .i64, dn)] = .ok (vs, p)) :
    ∃ (dv : Enc) (g : List Nat), vs = [dv] ∧ g.Perm (List.range T.toNat) ∧ raw .i64 T p = (g.map Nat.toUInt64).toArray ∧
      (∀ k, g.filter (dep · == k) = (List.range T.toNat).filter (dep · == k)) ∧
      (g.Pairwise fun i j => dep i ≤ dep j) ∧
      ∀ q < T.toNat, seenKey T [(.atom .i64, dv)] q = depKey (dep (g.getD q 0)) := by
  obtain ⟨-, hwf, hnn⟩ := colMap_closed (by lockstep) hdn
  have hs := size_raw (t := .i64) T dn hwf (by decide) (by decide) (by decide)
  obtain ⟨-, -, hperm, hvl, -⟩ := asc_perm T _ vs p ha
  obtain ⟨dv, rfl⟩ : ∃ dv, vs = [dv] := by
    match vs, hvl with
    | [dv], _ => exact ⟨dv, rfl⟩
  obtain ⟨-, -, hraw, hseen⟩ := kasc_grade ha (fun x hx => ⟨.i64, by simp at hx; subst hx; exact hwf⟩)
  obtain ⟨hgp, hgs⟩ := ascGrade_spec T.toNat (ascKeys T [(.atom .i64, dn)])
  rw [ascKeys_i64 T hnn] at hgp hgs hraw
  simp only [ascKeys_i64 T hnn] at hseen
  refine ⟨dv, _, rfl, hgp, hraw, fun k => ?_, ?_, fun q hq => ?_⟩
  · exact grade_filter (le := lexLe [(raw .i64 T dn).map (ordCode 8 false true)]) dep
      (fun i hi j hj => dn_lexLe hs hd h63 hi hj) hgp hgs k
  · refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) hgs
    rw [hgp.mem_iff, List.mem_range] at ha hb
    exact (dn_lexLe hs hd h63 ha hb).1 h.1
  · have hql : q < (ascGrade T.toNat [(raw .i64 T dn).map (ordCode 8 false true)]).length := by
      rw [hgp.length_eq]; simpa using hq
    have hz : (List.map (fun x => x.fst) [((AscKey.atom QAtomicType.i64), dn)]).zip [dv] = [(.atom .i64, dv)] := rfl
    rw [hz] at hseen
    rw [hseen q hql]
    have hm := (hgp.mem_iff (a := _)).1 (List.getElem_mem hql)
    rw [List.mem_range] at hm
    simp only [seenKey, ascKeys_i64 T hnn, List.map_cons, List.map_nil, dn_code hs hd hm, depKey,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hql, Option.getD_some]

/-- **Groups of a depth-sorted key column are the depths** (c6.3): where the keys `K` of `T` rows are equal exactly when
their depths `D` are, `D` is nondecreasing and no depth below an occurring one is missing, row `q` is in group `D q`, and
the first row of group `j` is the least row of depth `j`. -/
theorem groups_depth {K : Nat → List UInt64} {D : Nat → Nat} {T : Nat}
    (hK : ∀ a < T, ∀ b < T, K a = K b ↔ D a = D b) (hmono : ∀ a b, a ≤ b → b < T → D a ≤ D b)
    (hcont : ∀ q < T, ∀ v < D q, ∃ q' < T, D q' = v) :
    (∀ q < T, groupOf K T q = D q) ∧ ∀ j (hj : j < (firstsOf K T).length),
      (firstsOf K T)[j] < T ∧ D (firstsOf K T)[j] = j ∧ ∀ q < (firstsOf K T)[j], D q ≠ j := by
  obtain ⟨fp, hmem, hg, hg4, -, hf⟩ := firsts_spec K T
  have runs : ∀ a b c, a ≤ b → b ≤ c → c < T → K a = K c → K b = K a := fun a b c h1 h2 h3 h4 => by
    have e := (hK a (by omega) c h3).1 h4
    have := hmono a b h1 (by omega); have := hmono b c h2 h3
    exact (hK b (by omega) a (by omega)).2 (by omega)
  have hA : ∀ v, ∀ q < T, D q = v → groupOf K T q = v := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
    intro q hq hDq
    cases v with
    | zero =>
      have h0 : D 0 = 0 := by
        refine Decidable.byContradiction fun hne => ?_
        obtain ⟨q', hq', hD'⟩ := hcont 0 (by omega) 0 (by omega)
        have := hmono 0 q' (by omega) hq'; omega
      obtain ⟨hj, hle, -⟩ := hf 0 (by omega)
      have hz : groupOf K T 0 = 0 := by
        refine Decidable.byContradiction fun hne => ?_
        have := List.pairwise_iff_getElem.1 fp 0 (groupOf K T 0) (by omega) hj (by omega)
        omega
      rw [← hz]; exact (hg q hq 0 (by omega)).2 ((hK q hq 0 (by omega)).2 (by omega))
    | succ v =>
      obtain ⟨q', hq', hD'⟩ := hcont q hq v (by omega)
      have hq'q : q' < q := by
        refine Decidable.byContradiction fun hc => ?_
        have := hmono q q' (by omega) hq'; omega
      have hne : K q' ≠ K q := fun h => by have := (hK q' hq' q hq).1 h; omega
      have h1 := groupOf_lt_of_runs runs hq hq'q hne
      rw [ih v (by omega) q' hq' hD'] at h1
      refine Decidable.byContradiction fun hjne => ?_
      have hjl := groupOf_lt (g := K) (m := T) hq
      obtain ⟨hpT, -⟩ := (hmem _).1 (List.getElem_mem (show v + 1 < (firstsOf K T).length by omega))
      have hgp := hg4 (v + 1) (by omega)
      rcases Nat.lt_trichotomy (D (firstsOf K T)[v + 1]) (v + 1) with hw | hw | hw
      · have := ih _ hw _ hpT rfl; omega
      · have := (hg _ hpT q hq).2 ((hK _ hpT q hq).2 (by omega)); omega
      · have hqp : q < (firstsOf K T)[v + 1] := by
          refine Decidable.byContradiction fun hc => ?_
          have := hmono (firstsOf K T)[v + 1] q (by omega) hq; omega
        have := groupOf_lt_of_runs runs hpT hqp (fun h => by have := (hK _ hq _ hpT).1 h; omega)
        omega
  refine ⟨fun q hq => hA _ q hq rfl, fun j hj => ?_⟩
  obtain ⟨hpT, hfirst⟩ := (hmem _).1 (List.getElem_mem hj)
  have hDj : D (firstsOf K T)[j] = j := by rw [← hA _ _ hpT rfl]; exact hg4 j hj
  exact ⟨hpT, hDj, fun q hq e => hfirst q hq ((hK q (by omega) _ hpT).2 (by omega))⟩

/-- Below a level that occurs, every level occurs (`levelOf_gap`). -/
theorem levelOf_ne_nil_of_le {xs : List (Nat × Nat)} (h : DepthForest xs) {v : Nat} :
    ∀ i, levelOf xs (v + i) ≠ [] → levelOf xs v ≠ []
  | 0, hne => hne
  | i + 1, hne => levelOf_ne_nil_of_le h i fun e => hne (by
      rw [← Nat.add_assoc]; exact levelOf_gap h (k := v + i) e)

/-- **`hcont` of `levels_kseen`** (c7.1): on the depths `dep t = (xs[t]).1` of a `DepthForest` (the cellNodes rows
`depthRows` reads, cell after cell), no depth below an occurring one is missing. -/
theorem forest_cont {xs : List (Nat × Nat)} (h : DepthForest xs) {T : Nat} {dep : Nat → Nat} (hT : T = xs.length)
    (hd : ∀ t < T, dep t = (xs.getD t (0, 0)).1) : ∀ t < T, ∀ v < dep t, ∃ s < T, dep s = v := by
  intro t ht v hv
  have hmem : t ∈ levelOf xs (dep t) := by
    simp only [levelOf, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨by omega, (hd t ht).symm⟩
  have hne := levelOf_ne_nil_of_le h (v := v) (dep t - v) (by
    rw [Nat.add_sub_cancel' (by omega)]; exact fun e => by rw [e] at hmem; cases hmem)
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  have := lt_of_mem_levelOf hs
  simp only [levelOf, List.mem_filter, beq_iff_eq] at hs
  exact ⟨s, by omega, by rw [hd s (by omega)]; exact hs.2⟩


/-- **The kseen step of `Tab.levels`** (c6.3): over the sorted depths of `levels_kasc` (grade `g`, `dep` nondecreasing along
it, no depth below an occurring one missing), `kseen` answers the level `lev q = dep g[q]` of every sorted row as its
group words, and `F`, the first sorted row of each level `j` (the least `q` with `lev q = j`), as its firsts words. -/
theorem levels_kseen {T : USize} {dv : Enc} {dep : Nat → Nat} {g : List Nat} (hgp : g.Perm (List.range T.toNat))
    (hmono : g.Pairwise fun i j => dep i ≤ dep j) (h63 : ∀ t < T.toNat, dep t < 2 ^ 63)
    (hcont : ∀ t < T.toNat, ∀ v < dep t, ∃ s < T.toNat, dep s = v)
    (hseen : ∀ q < T.toNat, seenKey T [(.atom .i64, dv)] q = depKey (dep (g.getD q 0)))
    {k : Nat} {gw f : Enc} (hk : kseen T [(.atom .i64, dv)] = .ok (k, gw, f)) :
    ∃ F : List Nat, k = F.length ∧
      gw = wordsFoR (Array.ofFn (n := T.toNat) fun i => (dep (g.getD i.1 0)).toUInt64) ∧
      f = wordsFoR (F.map Nat.toUInt64).toArray ∧
      (∀ j (hj : j < F.length), F[j] < T.toNat ∧ dep (g.getD F[j] 0) = j ∧ ∀ q < F[j], dep (g.getD q 0) ≠ j) ∧
      ∀ q < T.toNat, dep (g.getD q 0) < F.length := by
  have hgl : g.length = T.toNat := by simpa using hgp.length_eq
  have hget : ∀ q (h : q < T.toNat), g.getD q 0 = g[q]'(by omega) := fun q h => by
    simp [List.getD_eq_getElem?_getD, h, hgl]
  have hlt : ∀ q (h : q < T.toNat), g.getD q 0 < T.toNat := fun q h => by
    have := hgp.mem_iff.1 (List.getElem_mem (show q < g.length by omega))
    rw [hget q h]; simpa using this
  have hmo : ∀ a b, a ≤ b → b < T.toNat → dep (g.getD a 0) ≤ dep (g.getD b 0) := fun a b hab hb => by
    rcases Nat.lt_or_eq_of_le hab with h | rfl
    · rw [hget a (by omega), hget b hb]
      exact List.pairwise_iff_getElem.1 hmono a b (by omega) (by omega) h
    · exact Nat.le_refl _
  have hco : ∀ q < T.toNat, ∀ v < dep (g.getD q 0), ∃ q' < T.toNat, dep (g.getD q' 0) = v := fun q hq v hv => by
    obtain ⟨s, hs, hsv⟩ := hcont _ (hlt q hq) v hv
    obtain ⟨q', hq', hq's⟩ := List.getElem_of_mem (hgp.mem_iff.2 (List.mem_range.2 hs))
    exact ⟨q', by omega, by rw [hget q' (by omega), hq's, hsv]⟩
  obtain ⟨hA, hB⟩ := groups_depth (K := seenKey T [(.atom .i64, dv)]) (D := fun q => dep (g.getD q 0)) (T := T.toNat)
    (fun a ha b hb => by
      rw [hseen a ha, hseen b hb]
      exact depKey_inj (h63 _ (hlt a ha)) (h63 _ (hlt b hb)))
    hmo hco
  obtain ⟨hk1, hk2, hk3⟩ := kseen_ok hk
  refine ⟨firstsOf (seenKey T [(.atom .i64, dv)]) T.toNat, hk1, ?_, hk3, hB, fun q hq => ?_⟩
  · rw [hk2]; congr 3; funext i; rw [hA i.1 i.2]
  · rw [← hA q hq]; exact groupOf_lt hq
/-- Sum of `w` below `a + d` is the sum below `a` and the sum over `[a, a + d)`. -/
theorem sum_range_add (w : Nat → Nat) (a d : Nat) :
    ((List.range (a + d)).map w).sum = ((List.range a).map w).sum + ((List.range d).map fun i => w (a + i)).sum := by
  rw [List.range_add]; simp [List.map_map, Function.comp_def]

/-- `kgather` of a null-free column is null-free. -/
theorem kgather_nul {m n : USize} {ix e o : Enc} (h : kgather m ix n e = .ok o) (hN : hasNul e = false) :
    hasNul o = false := by
  rw [kgather_plain h hN]; exact hasNul_wordsFoR _

/-- **The row/m/s steps of `Tab.levels`** (c7.2): with `r'` the payload rows in sorted order (`row (g q)`), `c` their
arities `ar (row (g q))`, `e` the arities summed before each (`Σ_{u<t} w u`, `w u = ar (row (g u))`), and `s` that sum
less the one before the level's first sorted row `F[lev t]`: `s[t] = Σ_{F[lev t] ≤ u < t} w u`, as words. -/
theorem levels_rows {T m : USize} {r p r' nx c P e gw f h1 h2 s : Enc} {g F : List Nat} {row ar lev : Nat → Nat}
    {k : Nat} (hT63 : T.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hgp : g.Perm (List.range T.toNat)) (hp : raw .i64 T p = (g.map Nat.toUInt64).toArray)
    (hrn : hasNul r = false) (hrow : ∀ t < T.toNat, row t < m.toNat ∧ (raw .i64 T r)[t]?.getD 0 = (row t).toUInt64)
    (hr' : kgather T p T r = .ok r') (hnn : hasNul nx = false)
    (hnx : ∀ j < m.toNat, (raw .i64 m nx)[j]?.getD 0 = (ar j).toUInt64) (hc : kgather T r' m nx = .ok c)
    (hP : colPrefix .add T c = .ok P) (he : colMap .sub T P c = .ok e)
    (hF : ∀ j (hj : j < F.length), F[j] < T.toNat ∧ lev F[j] = j ∧ ∀ q < F[j], lev q ≠ j)
    (hkU : k.toUSize.toNat = k) (hkF : k = F.length) (hl63 : ∀ t < T.toNat, lev t < 2 ^ 63)
    (hgw : gw = wordsFoR (Array.ofFn (n := T.toNat) fun i => (lev i.1).toUInt64))
    (hf : f = wordsFoR (F.map Nat.toUInt64).toArray)
    (h1h : kgather k.toUSize f T e = .ok h1) (h2h : kgather T gw k.toUSize h1 = .ok h2)
    (hs : colMap .sub T e h2 = .ok s) :
    ∀ t < T.toNat, (raw .i64 T r')[t]?.getD 0 = (row (g.getD t 0)).toUInt64 ∧
      (raw .i64 T c)[t]?.getD 0 = (ar (row (g.getD t 0))).toUInt64 ∧
      (raw .i64 T e)[t]?.getD 0 = ((List.range t).map fun u => ar (row (g.getD u 0))).sum.toUInt64 ∧
      ∃ hj : lev t < F.length, F[lev t] ≤ t ∧ (raw .i64 T s)[t]?.getD 0 =
        ((List.range (t - F[lev t])).map fun i => ar (row (g.getD (F[lev t] + i) 0))).sum.toUInt64 := by
  have hgl : g.length = T.toNat := by simpa using hgp.length_eq
  have hgt : ∀ t (h : t < T.toNat), g.getD t 0 = g[t]'(by omega) := fun t h => by
    simp [List.getD_eq_getElem?_getD, h, hgl]
  have hgT : ∀ t, t < T.toNat → g.getD t 0 < T.toNat := fun t h => by
    have := hgp.mem_iff.1 (List.getElem_mem (show t < g.length by omega))
    rw [hgt t h]; simpa using this
  have hpw : ∀ t < T.toNat, (raw .i64 T p)[t]?.getD 0 = (g.getD t 0).toUInt64 := fun t h => by
    rw [hp, hgt t h]; simp [hgl, h]
  have R' : ∀ t < T.toNat, (raw .i64 T r')[t]?.getD 0 = (row (g.getD t 0)).toUInt64 := fun t ht => by
    rw [(kgather_word hr' hrn t ht).2, hpw t ht, toNat_toUInt64 (by have := hgT t ht; omega)]
    exact (hrow _ (hgT t ht)).2
  have hcn := kgather_nul hc hnn
  have C : ∀ t < T.toNat, (raw .i64 T c)[t]?.getD 0 = (ar (row (g.getD t 0))).toUInt64 := fun t ht => by
    have hb := (hrow _ (hgT t ht)).1
    rw [(kgather_word hc hnn t ht).2, R' t ht, toNat_toUInt64 (by omega)]
    exact hnx _ hb
  have hPs := colPrefix_add_sum hP (fun u => ar (row (g.getD u 0))) C
  have hPn := (colPrefix_closed hP).2.2
  have hen := (colMap_closed (by lockstep) he).2.2
  have E : ∀ t < T.toNat, (raw .i64 T e)[t]?.getD 0 = ((List.range t).map fun u => ar (row (g.getD u 0))).sum.toUInt64 :=
    fun t ht => by
    obtain ⟨-, -, -, hev⟩ := colMap_raw he
    have := hev t ht
    rw [hPs t ht, C t ht] at this
    simp only [Op.eval, Except.ok.injEq] at this
    rw [← this, ← toUInt64_sub (by simp [List.range_succ])]
    congr 1
    simp [List.range_succ]
  have hfw : raw .i64 k.toUSize f = (F.map Nat.toUInt64).toArray := by
    rw [hf]; exact (wordsFoR_closed _ (by rw [hkU, hkF]; simp)).2.1
  have hgww : raw .i64 T gw = Array.ofFn (n := T.toNat) fun i => (lev i.1).toUInt64 := by
    rw [hgw]; exact (wordsFoR_closed _ (by simp)).2.1
  have hh1n := kgather_nul h1h hen
  have h2n := kgather_nul h2h hh1n
  intro t ht
  refine ⟨R' t ht, C t ht, E t ht, ?_⟩
  obtain ⟨hlk, hh2⟩ := kgather_word h2h hh1n t ht
  have hiw : (raw .i64 T gw)[t]?.getD 0 = (lev t).toUInt64 := by rw [hgww]; simp [ht]
  rw [hiw, toNat_toUInt64 (by have := hl63 t ht; omega)] at hlk hh2
  have hj : lev t < F.length := by omega
  obtain ⟨hFT, hFl, hFq⟩ := hF (lev t) hj
  have hFle : F[lev t] ≤ t := Decidable.byContradiction fun hc => hFq t (by omega) rfl
  refine ⟨hj, hFle, ?_⟩
  obtain ⟨-, hh1⟩ := kgather_word h1h hen (lev t) (by omega)
  have hfi : (raw .i64 k.toUSize f)[lev t]?.getD 0 = F[lev t].toUInt64 := by rw [hfw]; simp [hj]
  rw [hfi, toNat_toUInt64 (by omega), E _ hFT] at hh1
  obtain ⟨-, -, -, hsv⟩ := colMap_raw hs
  have := hsv t ht
  rw [hh2, hh1, E t ht] at this
  simp only [Op.eval, Except.ok.injEq] at this
  rw [← this, ← toUInt64_sub (by
    have := sum_range_add (fun u => ar (row (g.getD u 0))) F[lev t] (t - F[lev t])
    rw [Nat.add_sub_cancel' hFle] at this; omega)]
  have := sum_range_add (fun u => ar (row (g.getD u 0))) F[lev t] (t - F[lev t])
  rw [Nat.add_sub_cancel' hFle] at this
  congr 1; omega


/-- `Tab.levels` succeeding is its kernel steps succeeding, in order (the `rollF_unfold` style). -/
theorem Tab.levels_unfold {F : Lang.PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : Lang.PF.Cols false F m} {L : Levels} (h : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    ∃ (w G u b r dr db dn nx : Enc) (T : USize) (dv p : Enc) (k : Nat) (gw f r' c P e h1 h2 s : Enc),
      colMap .sub n up.enc lo.enc = .ok w ∧ expand n w = .ok (T, G, u) ∧ kgather T G n lo.enc = .ok b ∧
      colMap .add T b u = .ok r ∧ kgather T r m d.enc = .ok dr ∧ kgather T b m d.enc = .ok db ∧
      colMap .sub T dr db = .ok dn ∧ kasc T [(.atom .i64, dn)] = .ok ([dv], p) ∧
      kseen T [(.atom .i64, dv)] = .ok (k, gw, f) ∧ kgather T p T r = .ok r' ∧ Lang.PF.nX S = .ok nx ∧
      kgather T r' m nx = .ok c ∧ colPrefix .add T c = .ok P ∧ colMap .sub T P c = .ok e ∧
      kgather k.toUSize f T e = .ok h1 ∧ kgather T gw k.toUSize h1 = .ok h2 ∧ colMap .sub T e h2 = .ok s ∧
      L = ⟨T, r', k, gw, f, c, s⟩ := by
  unfold Tab.levels at h
  simp only [bind, Except.bind_eq_ok', pure, Except.pure] at h
  obtain ⟨w, hw, ⟨T, G, u⟩, hex, b, hgb, r, hr, dr, hdr, db, hdb, dn, hdn, ⟨vs, p⟩, ha, h⟩ := h
  rcases vs with _ | ⟨dv, _ | ⟨dv2, vs⟩⟩
  · cases h
  · simp only [Except.bind_eq_ok'] at h
    obtain ⟨⟨k, gw, f⟩, hk, r', hr', nx, hnx, c, hc, P, hP, e, he, h1, h1h, h2, h2h, s, hs, h⟩ := h
    simp only [Except.ok.injEq] at h
    exact ⟨w, G, u, b, r, dr, db, dn, nx, T, dv, p, k, gw, f, r', c, P, e, h1, h2, s, hw, hex, hgb, hr, hdr, hdb, hdn,
      ha, hk, hr', hnx, hc, hP, he, h1h, h2h, hs, h.symm⟩
  · cases h

/-- `Lang.PF.nX`'s words hold no null (`nX_spec` states their values, this their plainness: `colMap` of null-free columns
by `add`/`sub`/`mul`, a constant, or `kscan .null` whose output has none). -/
theorem Lang.PF.nX_nul : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (c : Lang.PF.Cols o F n) → {e : Enc} →
    Lang.PF.nX c = .ok e → hasNul e = false
  | _, _, .one, n, _, e, h => (colConst_plain h).2
  | _, _, .const _, n, _, e, h => (colConst_plain h).2
  | _, _, .X _, n, _, e, h => (colConst_plain h).2
  | _, _, .prod f g _, n, x, e, h => by
    simp only [Lang.PF.nX, bind, Except.bind_eq_ok'] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have na := Lang.PF.nX_nul x.1 ha
    have nb := Lang.PF.nX_nul x.2 hb
    exact (colMap_closed (by lockstep) h).2.2
  | _, _, .sum f g _, n, s, e, h => by
    rcases hv : scView _ s with ⟨hh, x⟩ | ⟨hh, tag, x, y⟩
    · cases f with
      | X _ =>
        simp only [Lang.PF.nX, hv, bind, Except.bind_eq_ok', pure, Except.pure] at h
        obtain ⟨r, hr, hre⟩ := h
        cases hre
        exact (kscan_closed (by simp [kscanStream]) (Or.inl (by decide)) hr).2.2
      | one | const _ =>
        simp only [Lang.PF.nX, hv] at h
        exact (colConst_plain h).2
      | sum _ _ _ => exact nomatch (Obj.band_some hh).1
      | prod _ _ _ => exact nomatch (Obj.band_some hh).1
    · simp only [Lang.PF.nX, hv, bind, Except.bind_eq_ok'] at h
      obtain ⟨a, ha, w, hw, d₀, hd₀, d, hd, m, hm, h⟩ := h
      have na := Lang.PF.nX_nul x ha
      have nb := Lang.PF.nX_nul y hd₀
      have nw : hasNul w = false := (colMap_closed (by lockstep) hw (Or.inl (by decide))).2.2
      have nd : hasNul d = false := (colMap_closed (by lockstep) hd).2.2
      have nm : hasNul m = false := (colMap_closed (by lockstep) hm).2.2
      exact (colMap_closed (by lockstep) h).2.2

/-- The count of `X` places of payload row `j` of a `fix F` side `S` (`nX_spec`'s words, as a natural; `0` past the rows). -/
def Lang.PF.arAt {F : Lang.PF Obj true} {m : USize} (S : Lang.PF.Cols false F m) (j : Nat) : Nat :=
  if h : j < m.toNat then F.Sh.2 (Lang.PF.row S ⟨j, h⟩) else 0

/-- **`Tab.levels`, assembled** (c8.1): over cells `[SN i, EN i)` whose nodes `cellNodes` read as the `DepthForest xs`
(`xs[t] = (depth, arity)` of node `t`, the depth as the `d`-difference to its root, the arity as the shape row's `X`
count), `Tab.levels` answers a grade `g` of the nodes (a permutation, stable by depth) whose sorted row `q`
(node `g[q]`, depth `lev q`) carries: the level `lev q`, the payload row, the arity, and the arities summed from the first
sorted row `F[lev q]` of its level up to it. The levels are `levelOf`: level `k` is the nodes of the sorted rows of depth `k`. -/
theorem levels_children {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {L : Levels} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hse : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64)
    (hb : ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i))
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hxs : DepthForest xs) (hlen : xs.length = (cellNodes n.toNat SN fun i => EN i - SN i).length)
    (hdn : ∀ t < xs.length, (xs.getD t (0, 0)).1 < 2 ^ 63 ∧
      (raw .i64 m d.enc)[((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).2]?.getD 0 -
        (raw .i64 m d.enc)[((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).1]?.getD 0 =
        (xs.getD t (0, 0)).1.toUInt64)
    (har : ∀ t < xs.length, (xs.getD t (0, 0)).2 =
      Lang.PF.arAt S ((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).2)
    (h : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    ∃ (g Fs : List Nat), g.Perm (List.range xs.length) ∧ L.T.toNat = xs.length ∧
      (∀ k, levelOf xs k = ((List.range xs.length).filter fun q => (xs.getD (g.getD q 0) (0, 0)).1 == k).map (g.getD · 0)) ∧
      (∀ a b, a ≤ b → b < xs.length → (xs.getD (g.getD a 0) (0, 0)).1 ≤ (xs.getD (g.getD b 0) (0, 0)).1) ∧
      L.nlev = Fs.length ∧ (∀ j (hj : j < Fs.length), (raw .i64 L.nlev.toUSize L.first)[j]?.getD 0 = Fs[j].toUInt64) ∧
      (∀ j (hj : j < Fs.length), Fs[j] < xs.length ∧ (xs.getD (g.getD Fs[j] 0) (0, 0)).1 = j ∧
        ∀ q < Fs[j], (xs.getD (g.getD q 0) (0, 0)).1 ≠ j) ∧
      (∀ q < xs.length, (xs.getD (g.getD q 0) (0, 0)).1 < Fs.length) ∧
      ∀ q < xs.length, (raw .i64 L.T L.lev)[q]?.getD 0 = (xs.getD (g.getD q 0) (0, 0)).1.toUInt64 ∧
        (raw .i64 L.T L.row)[q]?.getD 0 =
          ((cellNodes n.toNat SN fun i => EN i - SN i).getD (g.getD q 0) (0, 0)).2.toUInt64 ∧
        (raw .i64 L.T L.m)[q]?.getD 0 = (xs.getD (g.getD q 0) (0, 0)).2.toUInt64 ∧
        ∃ hj : (xs.getD (g.getD q 0) (0, 0)).1 < Fs.length, Fs[(xs.getD (g.getD q 0) (0, 0)).1] ≤ q ∧
          (raw .i64 L.T L.s)[q]?.getD 0 =
            ((List.range (q - Fs[(xs.getD (g.getD q 0) (0, 0)).1])).map fun i =>
              (xs.getD (g.getD (Fs[(xs.getD (g.getD q 0) (0, 0)).1] + i) 0) (0, 0)).2).sum.toUInt64 := by
  obtain ⟨w, G, u, b, r, dr, db, dn, nx, T, dv, p, k, gw, f, r', c, P, e, h1, h2, s, hw, hex, hgb, hr, hdr, hdb, hdn',
    ha, hk, hr', hnS, hc, hP, he, h1h, h2h, hs', rfl⟩ := Tab.levels_unfold h
  obtain ⟨hTn, hpro⟩ := levels_prologue hn63 hm63 hse hb hs hw hex hgb hr hdr hdb hdn'
  have hTx : T.toNat = xs.length := by rw [hTn, hlen]
  have hT63 : T.toNat < 2 ^ 63 := by rw [hTn, cellNodes_length]; exact hs
  have hnb : hasNul b = false := kgather_nul hgb lo.plain
  have hnu : hasNul u = false := expand_plain hex
  have hrn : hasNul r = false := (colMap_closed (by lockstep) hr).2.2
  have hnn : hasNul nx = false := Lang.PF.nX_nul S hnS
  have hd : ∀ t < T.toNat, (raw .i64 T dn)[t]?.getD 0 = ((xs.getD t (0, 0)).1).toUInt64 := fun t ht => by
    obtain ⟨-, -, -, h4⟩ := hpro t ht
    rw [h4]; exact (hdn t (by omega)).2
  have h63 : ∀ t < T.toNat, (xs.getD t (0, 0)).1 < 2 ^ 63 := fun t ht => (hdn t (by omega)).1
  obtain ⟨dv', g, hvs, hgp, hraw, hgf, hmono, hseen⟩ := levels_kasc (dep := fun t => (xs.getD t (0, 0)).1) hdn' hd h63 ha
  have hdv : dv' = dv := by simpa using hvs.symm
  subst hdv
  have hcont := forest_cont hxs hTx (dep := fun t => (xs.getD t (0, 0)).1) (fun t _ => rfl)
  obtain ⟨Fs, hkF, hgw, hf, hFs, hcov⟩ :=
    levels_kseen (dep := fun t => (xs.getD t (0, 0)).1) hgp hmono h63 hcont hseen hk
  have hgl : g.length = T.toNat := by simpa using hgp.length_eq
  have hgt : ∀ t (h : t < T.toNat), g.getD t 0 = g[t]'(by omega) := fun t h => by
    simp [List.getD_eq_getElem?_getD, h, hgl]
  have hmo : ∀ a b, a ≤ b → b < T.toNat → (xs.getD (g.getD a 0) (0, 0)).1 ≤ (xs.getD (g.getD b 0) (0, 0)).1 :=
    fun a b hab hb => by
    rcases Nat.lt_or_eq_of_le hab with hl | rfl
    · rw [hgt a (by omega), hgt b (by omega)]
      exact List.pairwise_iff_getElem.1 hmono a b (by omega) (by omega) hl
    · exact Nat.le_refl _
  have hge : ∀ j (hj : j < Fs.length), j ≤ Fs[j] := fun j => by
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hlt : Fs[j] < Fs[j + 1] := Decidable.byContradiction fun hc => by
        have := hmo _ _ (by omega : Fs[j + 1] ≤ Fs[j]) (hFs j (by omega)).1
        rw [(hFs (j + 1) hj).2.1, (hFs j (by omega)).2.1] at this; omega
      omega
  have hkT : k ≤ T.toNat := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · omega
    · have := hge (k - 1) (by omega); have := (hFs (k - 1) (by omega)).1; omega
  have hkU : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by have := T.toNat_lt_size; omega)
  have hgT : ∀ t, t < T.toNat → g.getD t 0 < T.toNat := fun t h => by
    have := hgp.mem_iff.1 (List.getElem_mem (show t < g.length by omega))
    rw [hgt t h]; simpa using this
  have hnx' : ∀ j < m.toNat, (raw .i64 m nx)[j]?.getD 0 = (Lang.PF.arAt S j).toUInt64 := fun j hj => by
    have := ((Lang.PF.nX_spec S hnS).2 ⟨j, hj⟩)
    simpa [Lang.PF.arAt, hj] using this
  have hR := levels_rows (T := T) (m := m) (p := p) (r' := r') (nx := nx) (c := c) (P := P) (e := e) (gw := gw)
    (f := f) (h1 := h1) (h2 := h2) (s := s) (g := g) (F := Fs)
    (row := fun t => ((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).2) (ar := Lang.PF.arAt S)
    (lev := fun q => (xs.getD (g.getD q 0) (0, 0)).1) hT63 hm63 hgp hraw hrn
    (fun t ht => ⟨(hpro t ht).1, (hpro t ht).2.2.1⟩) hr' hnn hnx' hc hP he (fun j hj => hFs j hj) hkU hkF
    (fun t ht => h63 _ (hgT t ht)) hgw hf h1h h2h hs'
  have hgww : raw .i64 T gw = Array.ofFn (n := T.toNat) fun i => ((xs.getD (g.getD i.1 0) (0, 0)).1).toUInt64 := by
    rw [hgw]; exact (wordsFoR_closed _ (by simp)).2.1
  have hfw : raw .i64 k.toUSize f = (Fs.map Nat.toUInt64).toArray := by
    rw [hf]; exact (wordsFoR_closed _ (by rw [hkU, hkF]; simp)).2.1
  refine ⟨g, Fs, by rw [← hTx]; exact hgp, hTx, fun k' => ?_, fun a b hab hb => ?_, hkF,
    fun j hj => by show (raw .i64 k.toUSize f)[j]?.getD 0 = _; rw [hfw]; simp [hj],
    fun j hj =>⟨by have := (hFs j hj).1; omega, (hFs j hj).2⟩, fun q hq' => by rw [← hTx] at hq'; exact hcov q hq',
    fun q hq' => ?_⟩
  · have e1 := filter_positions g (fun t => (xs.getD t (0, 0)).1) k'
    have e2 := hgf k'
    rw [hgl, hTx] at e1
    rw [hTx] at e2
    unfold levelOf
    rw [e1, e2]
  · exact hmo a b hab (by omega)
  · have hq : q < T.toNat := by omega
    obtain ⟨R1, C1, -, hjx, hFle, hsv⟩ := hR q hq
    have hFle' : Fs[(xs.getD (g.getD q 0) (0, 0)).1] ≤ q := hFle
    refine ⟨?_, R1, ?_, hjx, hFle, ?_⟩
    · show (raw .i64 T gw)[q]?.getD 0 = _
      rw [hgww]; simp [hq]
    · show (raw .i64 T c)[q]?.getD 0 = _
      rw [C1, har _ (by have := hgT q hq; omega)]
    · show (raw .i64 T s)[q]?.getD 0 = _
      rw [hsv]
      congr 2
      apply List.map_congr_left
      intro i hi
      have hi' : i < q - Fs[(xs.getD (g.getD q 0) (0, 0)).1] := List.mem_range.1 hi
      have hgi := hgT (Fs[(xs.getD (g.getD q 0) (0, 0)).1] + i) (by omega)
      exact (har (g.getD (Fs[(xs.getD (g.getD q 0) (0, 0)).1] + i) 0) (by omega)).symm

/-- **The children of a level, by position** (c8.2, architecture §8.7.1): the `j`-th child, `j` below the arity, of the
`p`-th node of level `k` is the entry of level `k + 1` at `Σ_{i<p} arity(level k [i]) + j` (the `s` word of the node's sorted
row, once its level's nodes are `g[F[k] + p]`). -/
theorem levels_child_pos {xs : List (Nat × Nat)} (h : DepthForest xs) (k p j : Nat) (hp : p < (levelOf xs k).length)
    (hj : j < (xs.getD ((levelOf xs k).getD p 0) (0, 0)).2) :
    ∃ i, (levelOf xs (k + 1))[((List.range p).map fun i => (xs.getD ((levelOf xs k).getD i 0) (0, 0)).2).sum + j]? =
        some i ∧ parentOf xs i = some ((levelOf xs k).getD p 0) := by
  have hl := levels_parents h k
  have hg : (List.range (levelOf xs k).length).map ((levelOf xs k).getD · 0) = levelOf xs k :=
    List.ext_getElem (by simp) fun t h1 h2 => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hf : (levelOf xs k).flatMap (fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) =
      ((List.range (levelOf xs k).length).map fun p =>
        List.replicate (xs.getD ((levelOf xs k).getD p 0) (0, 0)).2 (some ((levelOf xs k).getD p 0))).flatten := by
    conv => lhs; rw [← hg]
    rw [List.flatMap_def, List.map_map]; rfl
  have := getElem?_flatten_runs (fun p =>
    List.replicate (xs.getD ((levelOf xs k).getD p 0) (0, 0)).2 (some ((levelOf xs k).getD p 0))) _ p j hp
    (by simpa using hj)
  simp only [List.length_replicate] at this
  rw [← hf, ← hl, List.getElem?_map, List.getElem?_replicate] at this
  cases e : (levelOf xs (k + 1))[((List.range p).map fun i => (xs.getD ((levelOf xs k).getD i 0) (0, 0)).2).sum + j]? with
  | none =>
    rw [e] at this; simp only [Option.map_none] at this
    simp [List.getD_eq_getElem?_getD] at hj this; omega
  | some i =>
    rw [e] at this; simp only [Option.map_some, if_pos hj, Option.some.injEq] at this
    exact ⟨i, rfl, this⟩

/-- **A level is a block of sorted rows** (c9.1): with `lev` nondecreasing, every level below `Fs.length` met, and `Fs[k]` the
least row of level `k`, level `k` is exactly the rows `[Fs[k], Fs[k+1])` (`N` past the last level). -/
theorem levels_blk {N : Nat} {lev : Nat → Nat} {Fs : List Nat}
    (hmono : ∀ a b, a ≤ b → b < N → lev a ≤ lev b) (hcov : ∀ q < N, lev q < Fs.length)
    (hF : ∀ j (hj : j < Fs.length), Fs[j] < N ∧ lev Fs[j] = j ∧ ∀ q < Fs[j], lev q ≠ j)
    {k : Nat} (hk : k < Fs.length) (q : Nat) :
    (q < N ∧ lev q = k) ↔ (Fs[k] ≤ q ∧ q < Fs.getD (k + 1) N) := by
  obtain ⟨hk1, hk2, hk3⟩ := hF k hk
  by_cases hs : k + 1 < Fs.length
  · obtain ⟨hs1, hs2, hs3⟩ := hF (k + 1) hs
    have hg : Fs.getD (k + 1) N = Fs[k + 1] := by simp [List.getD_eq_getElem?_getD, hs]
    rw [hg]
    constructor
    · rintro ⟨hq, hl⟩
      refine ⟨Decidable.byContradiction fun hc => hk3 q (by omega) hl, Decidable.byContradiction fun hc => ?_⟩
      have := hmono _ _ (by omega : Fs[k + 1] ≤ q) hq
      omega
    · rintro ⟨h1, h2⟩
      have a1 := hmono _ _ h1 (by omega : q < N)
      have a2 := hmono q Fs[k + 1] (by omega) hs1
      have a3 := hs3 q h2
      rw [hk2] at a1
      rw [hs2] at a2
      exact ⟨by omega, by omega⟩
  · have hg : Fs.getD (k + 1) N = N := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show Fs.length ≤ k + 1 by omega)]
    rw [hg]
    constructor
    · rintro ⟨hq, hl⟩
      exact ⟨Decidable.byContradiction fun hc => hk3 q (by omega) hl, hq⟩
    · rintro ⟨h1, h2⟩
      have a1 := hmono _ _ h1 h2
      have a2 := hcov q h2
      rw [hk2] at a1
      exact ⟨h2, by omega⟩

/-- The level-`k` rows are the contiguous block `range' Fs[k] (Fs[k+1] - Fs[k])`. -/
theorem levels_filter {N : Nat} {lev : Nat → Nat} {Fs : List Nat}
    (hmono : ∀ a b, a ≤ b → b < N → lev a ≤ lev b) (hcov : ∀ q < N, lev q < Fs.length)
    (hF : ∀ j (hj : j < Fs.length), Fs[j] < N ∧ lev Fs[j] = j ∧ ∀ q < Fs[j], lev q ≠ j)
    {k : Nat} (hk : k < Fs.length) :
    (List.range N).filter (fun q => lev q == k) = List.range' Fs[k] (Fs.getD (k + 1) N - Fs[k]) := by
  have hmem : ∀ q, q ∈ (List.range N).filter (fun q => lev q == k) ↔ q ∈ List.range' Fs[k] (Fs.getD (k + 1) N - Fs[k]) :=
    fun q => by
    rw [List.mem_filter, List.mem_range, List.mem_range'_1, beq_iff_eq, levels_blk hmono hcov hF hk q]
    have := (levels_blk hmono hcov hF hk (Fs[k])).1 ⟨(hF k hk).1, (hF k hk).2.1⟩
    omega
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega)
    (List.pairwise_lt_range.filter _) List.pairwise_lt_range' (List.perm_iff_count.2 fun a => ?_)
  rw [List.Nodup.count (List.nodup_range.filter _), List.Nodup.count (List.nodup_range' 1)]
  simp only [hmem]

/-- **The children block** (c9.1): level `k` is the block of sorted rows `[Fs[k], Fs[k] + |level k|)`, which ends at the next
level's first row; level `k + 1` has as many nodes as level `k` has child places; and the children of the `p`-th node `t` of
level `k` are the level-`(k+1)` entries from `s_t = Σ_{i<p} arity(g[Fs[k] + i])` (the `s` word of `levels_children`), as many as
`t`'s arity. -/
theorem levels_block_children {xs : List (Nat × Nat)} (h : DepthForest xs) {g Fs : List Nat}
    (hlev : ∀ k, levelOf xs k =
      ((List.range xs.length).filter fun q => (xs.getD (g.getD q 0) (0, 0)).1 == k).map (g.getD · 0))
    (hmono : ∀ a b, a ≤ b → b < xs.length → (xs.getD (g.getD a 0) (0, 0)).1 ≤ (xs.getD (g.getD b 0) (0, 0)).1)
    (hcov : ∀ q < xs.length, (xs.getD (g.getD q 0) (0, 0)).1 < Fs.length)
    (hF : ∀ j (hj : j < Fs.length), Fs[j] < xs.length ∧ (xs.getD (g.getD Fs[j] 0) (0, 0)).1 = j ∧
      ∀ q < Fs[j], (xs.getD (g.getD q 0) (0, 0)).1 ≠ j)
    {k : Nat} (hk : k < Fs.length) :
    Fs.getD (k + 1) xs.length = Fs[k] + (levelOf xs k).length ∧
    (∀ p < (levelOf xs k).length, Fs[k] + p < xs.length ∧ (xs.getD (g.getD (Fs[k] + p) 0) (0, 0)).1 = k ∧
      g.getD (Fs[k] + p) 0 = (levelOf xs k).getD p 0) ∧
    (levelOf xs (k + 1)).length = ((levelOf xs k).map fun i => (xs.getD i (0, 0)).2).sum ∧
    ∀ p < (levelOf xs k).length, ∀ j < (xs.getD ((levelOf xs k).getD p 0) (0, 0)).2,
      ∃ i, (levelOf xs (k + 1))[((List.range p).map fun i => (xs.getD (g.getD (Fs[k] + i) 0) (0, 0)).2).sum + j]? =
        some i ∧ parentOf xs i = some ((levelOf xs k).getD p 0) := by
  have e := levels_filter hmono hcov hF hk
  have hlk : levelOf xs k = (List.range' Fs[k] (Fs.getD (k + 1) xs.length - Fs[k])).map (g.getD · 0) := by
    rw [hlev k, e]
  have hle : Fs[k] < Fs.getD (k + 1) xs.length :=
    ((levels_blk hmono hcov hF hk (Fs[k])).1 ⟨(hF k hk).1, (hF k hk).2.1⟩).2
  have hlen : (levelOf xs k).length = Fs.getD (k + 1) xs.length - Fs[k] := by rw [hlk]; simp
  have hel : ∀ p < (levelOf xs k).length, g.getD (Fs[k] + p) 0 = (levelOf xs k).getD p 0 := fun p hp => by
    rw [hlk]
    rw [hlen] at hp
    generalize Fs.getD (k + 1) xs.length - Fs[k] = c at hp ⊢
    simp [List.getD_eq_getElem?_getD, hp]
  refine ⟨by omega, fun p hp => ?_, ?_, fun p hp j hj => ?_⟩
  · have := (levels_blk hmono hcov hF hk (Fs[k] + p)).2 ⟨by omega, by omega⟩
    exact ⟨this.1, this.2, hel p hp⟩
  · have := congrArg List.length (levels_parents h k)
    simp only [List.length_map, List.length_flatMap, List.length_replicate] at this
    rw [this]
  · obtain ⟨i, hi, hpar⟩ := levels_child_pos h k p j hp hj
    refine ⟨i, ?_, hpar⟩
    rw [← hi]
    congr 3
    apply List.map_congr_left
    intro a ha
    rw [hel a (by have := List.mem_range.1 ha; omega)]
theorem forIn'_list_ok {ε α : Type} : ∀ (l : List α) (f : (a : α) → a ∈ l → PUnit → Except ε (ForInStep PUnit)) (r : PUnit),
    (∀ a ha, f a ha ⟨⟩ = .ok (.yield ⟨⟩) ∨ ∃ e, f a ha ⟨⟩ = .error e) →
    forIn' l PUnit.unit f = .ok r → ∀ a ha, f a ha ⟨⟩ = .ok (.yield ⟨⟩)
  | [], f, r, hy, h, a, ha => by cases ha
  | b :: l, f, r, hy, h, a, ha => by
    rw [List.forIn'_cons] at h
    rcases hy b (List.mem_cons_self) with hb | ⟨e, hb⟩
    · rw [hb] at h
      simp only [bind] at h
      rcases List.mem_cons.1 ha with rfl | hl
      · exact hb
      · exact forIn'_list_ok l (fun a' m => f a' (List.mem_cons_of_mem _ m)) r
          (fun a' m => hy a' _) h a hl
    · rw [hb] at h; simp [bind, Except.bind] at h

/-- **A `fix F` side that passes `treeCheck`**: its cell check finds no cell, and `depthBadAt` finds no node in any owned cell. -/
theorem treeCheck_fix {o : Bool} {F : Lang.PF Obj true} {n m : USize} {lo hi : ColB o .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {P : Fin n.toNat → Bool}
    (h : ValsB.treeCheck (A := .fix F) (⟨m, lo, hi, d, f⟩ : ValsB o (.fix F) n) P = .ok ()) :
    cellTreeBad F lo hi f P = none ∧ ∀ i (hi' : i < n.toNat), P ⟨i, hi'⟩ = true →
      depthBadAt F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
        ((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[((ColB.rowsImpl lo)[i]?.getD 0).toInt.toNat]?.getD 0)
        (((ColB.rowsImpl hi)[i]?.getD 0).toInt.toNat - ((ColB.rowsImpl lo)[i]?.getD 0).toInt.toNat)
        ((ColB.rowsImpl lo)[i]?.getD 0).toInt.toNat [] = none := by
  simp only [ValsB.treeCheck, bind] at h
  rcases hc : cellTreeBad F lo hi f P with _ | c
  · simp only [hc] at h
    refine ⟨rfl, fun i hi' hp => ?_⟩
    simp only [pure, Except.pure] at h
    obtain ⟨-, -, h⟩ := Except.bind_eq_ok'.1 h
    obtain ⟨r, hr, -⟩ := Except.bind_eq_ok'.1 h
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at hr
    have key := forIn'_list_ok _ _ r (fun a ha => ?_) hr i (by simp [Std.Legacy.Range.size]; omega)
    · rw [if_pos hp] at key
      rcases hb : depthBadAt F.Sh.snd (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)
        ((Array.ofFn fun i : Fin m.toNat => (d.get i).toInt)[((ColB.rowsImpl lo)[i]?.getD 0).toInt.toNat]?.getD 0)
        (((ColB.rowsImpl hi)[i]?.getD 0).toInt.toNat - ((ColB.rowsImpl lo)[i]?.getD 0).toInt.toNat)
        ((ColB.rowsImpl lo)[i]?.getD 0).toInt.toNat [] with _ | ⟨j, e⟩
      · rfl
      · simp only [hb] at key
        simp [Except.bind] at key
    · split
      · split
        · right; exact ⟨_, rfl⟩
        · left; rfl
      · left; rfl
  · simp only [hc] at h
    cases h

/-- Cell bound `SN` read back through `ColB.rowsImpl`'s `Int64` value: the word is `SN`'s. -/
theorem cellLo_eq {n : USize} (x : Arr .i64 n) {i SN : Nat} (hi : i < n.toNat) (hS : SN < 2 ^ 63)
    (h : (raw .i64 n x.enc)[i]?.getD 0 = SN.toUInt64) :
    ((ColB.rowsImpl (o := false) x)[i]?.getD 0).toInt.toNat = SN := by
  have e : (ColB.rowsImpl (o := false) x)[i]?.getD 0 = x.get ⟨i, hi⟩ := by
    rw [ColB.rowsImpl_eq]; simp [ColB.get, hi]
  rw [e, Arr.get_i64, h]
  unfold Int64.toInt BitVec.toInt
  have : SN.toUInt64.toInt64.toBitVec.toNat = SN := by
    show SN.toUInt64.toNat = SN
    simp [Nat.toUInt64]; omega
  rw [this]
  split <;> omega

/-- The `(depth, arity)` rows of the cells `[SN i, EN i)` of the payload rows `rs`, cell after cell (`depthRows` per cell,
depths `ds - ds[SN i]`). -/
def cellForest {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat) :
    List (Nat × Nat) :=
  (List.range n).flatMap fun i => depthRows ar ds (ds[SN i]?.getD 0) ((rs.toList.drop (SN i)).take (EN i - SN i)) (SN i)

/-- Each cell contributes its width: `EN i - SN i` rows, as `cellNodes` lays them out. -/
theorem cellForest_length {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i) :
    (cellForest ar rs ds n SN EN).length = (cellNodes n SN fun i => EN i - SN i).length := by
  rw [cellNodes_length, cellForest, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  have := hb i (List.mem_range.1 hi)
  simp only [depthRows, List.length_map, List.length_zipIdx, List.length_take, List.length_drop, Array.length_toList]
  omega

/-- **The cells `treeCheck` passes are one `DepthForest`**: each cell one tree (`TreeOK`) whose depths `depthBadAt` finds
right, cell after cell. -/
theorem cellForest_forest {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    (ht : ∀ i < n, TreeOK ar ((rs.toList.drop (SN i)).take (EN i - SN i)))
    (hd : ∀ i < n, depthBadAt ar rs ds (ds[SN i]?.getD 0) (EN i - SN i) (SN i) [] = none) :
    DepthForest (cellForest ar rs ds n SN EN) := by
  rw [cellForest, List.flatMap_def]
  apply DepthForest.flatten
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  exact DepthForest.of_cell (ht i (List.mem_range.1 hi)) (hd i (List.mem_range.1 hi))

/-- **`hxs` of `levels_children`**: a `fix F` side that passes `treeCheck`, over cells `[SN i, EN i)` (the `lo`/`up` words),
reads as the `DepthForest` `cellForest`. -/
theorem fix_forest {F : Lang.PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {SN EN : Nat → Nat}
    (h : ValsB.treeCheck (A := .fix F) (⟨m, lo, up, d, f⟩ : ValsB false (.fix F) n) (fun _ => true) = .ok ())
    (hse : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64)
    (hS : ∀ i, SN i < 2 ^ 63) (hE : ∀ i, EN i < 2 ^ 63) :
    DepthForest (cellForest F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN) := by
  obtain ⟨hc, hd⟩ := treeCheck_fix h
  apply cellForest_forest
  · intro i hi
    have := cellTreeBad_none hc ⟨i, hi⟩ rfl
    rw [sliceRows_eq, cellLo_eq lo hi (hS i) (hse i hi).1, cellLo_eq up hi (hE i) (hse i hi).2] at this
    rwa [Lang.PF.rowsImpl_eq]
  · intro i hi
    have := hd i hi rfl
    rwa [cellLo_eq lo hi (hS i) (hse i hi).1, cellLo_eq up hi (hE i) (hse i hi).2] at this

/-- Node `u` of cell `i` is entry `u` of that cell's `depthRows`, at `Σ_{<i} width + u` in `cellForest`. -/
theorem cellForest_getD {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i) {i u : Nat} (hi : i < n) (hu : u < EN i - SN i)
    (hr : SN i + u < rs.size) :
    (cellForest ar rs ds n SN EN).getD (((List.range i).map fun j => EN j - SN j).sum + u) (0, 0) =
      (((ds[SN i + u]?.getD 0) - (ds[SN i]?.getD 0)).toNat, ar rs[SN i + u]) := by
  have hlen : ∀ g, g < n → (depthRows ar ds (ds[SN g]?.getD 0) ((rs.toList.drop (SN g)).take (EN g - SN g)) (SN g)).length
      = EN g - SN g := fun g hg => by
    have := hb g hg
    simp only [depthRows, List.length_map, List.length_zipIdx, List.length_take, List.length_drop, Array.length_toList]
    omega
  have hl : ((List.range i).map fun g => (depthRows ar ds (ds[SN g]?.getD 0) ((rs.toList.drop (SN g)).take (EN g - SN g))
      (SN g)).length).sum = ((List.range i).map fun j => EN j - SN j).sum := by
    congr 1
    apply List.map_congr_left
    intro g hg
    exact hlen g (by have := List.mem_range.1 hg; omega)
  have := getElem?_flatten_runs (fun g => depthRows ar ds (ds[SN g]?.getD 0) ((rs.toList.drop (SN g)).take (EN g - SN g))
    (SN g)) n i u hi (by rw [hlen i hi]; exact hu)
  rw [hl] at this
  rw [List.getD_eq_getElem?_getD, cellForest, List.flatMap_def, this]
  simp [depthRows, hu, hr]

/-- A position of `cellNodes` is node `u` of a cell `i`, and its `cellForest` entry is that node's `(depth, arity)`. -/
theorem cellForest_entry {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (n : Nat) (SN EN : Nat → Nat)
    (hb : ∀ i < n, EN i ≤ rs.size ∨ EN i = SN i) {t : Nat}
    (ht : t < (cellNodes n SN fun i => EN i - SN i).length) :
    ∃ i u, i < n ∧ u < EN i - SN i ∧ ∃ hr : SN i + u < rs.size,
      (cellNodes n SN fun i => EN i - SN i).getD t (0, 0) = (SN i, SN i + u) ∧
      (cellForest ar rs ds n SN EN).getD t (0, 0) =
        (((ds[SN i + u]?.getD 0) - (ds[SN i]?.getD 0)).toNat, ar rs[SN i + u]) := by
  rw [cellNodes_length] at ht
  obtain ⟨i, hi, h1, h2⟩ := exists_run (fun i => EN i - SN i) n t ht
  obtain ⟨u, rfl⟩ : ∃ u, t = ((List.range i).map fun j => EN j - SN j).sum + u := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
  have hu : u < EN i - SN i := by omega
  have hr : SN i + u < rs.size := by have := hb i hi; omega
  exact ⟨i, u, hi, hu, hr, cellNodes_getD hi hu, cellForest_getD ar rs ds n SN EN hb hi hu hr⟩

/-- **`hdn` of `levels_children`**: for the `cellForest` of a `fix F` side that passes `treeCheck`, the `d`-difference word of
node `t` is its depth (a natural below `2^63`). -/
theorem fix_dn {F : Lang.PF Obj true} {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {f : Lang.PF.Cols false F m} {SN EN : Nat → Nat}
    (h : ValsB.treeCheck (A := .fix F) (⟨m, lo, up, d, f⟩ : ValsB false (.fix F) n) (fun _ => true) = .ok ())
    (hse : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64)
    (hb : ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i)) (hE : ∀ i, EN i < 2 ^ 63) :
    ∀ t < (cellNodes n.toNat SN fun i => EN i - SN i).length,
      ((cellForest F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN).getD t
          (0, 0)).1 < 2 ^ 63 ∧
      (raw .i64 m d.enc)[((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).2]?.getD 0 -
        (raw .i64 m d.enc)[((cellNodes n.toNat SN fun i => EN i - SN i).getD t (0, 0)).1]?.getD 0 =
        ((cellForest F.Sh.2 (Lang.PF.rowsImpl f) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN).getD t
          (0, 0)).1.toUInt64 := by
  obtain ⟨-, hd⟩ := treeCheck_fix h
  have hsz : (Lang.PF.rowsImpl f).size = m.toNat := by rw [Lang.PF.rowsImpl_eq]; exact Array.size_ofFn
  intro t ht
  obtain ⟨i, u, hi, hu, hr, e1, e2⟩ := cellForest_entry F.Sh.2 (Lang.PF.rowsImpl f)
    (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN (fun i _ => by have := (hb i).2.2; omega) ht
  rw [e1, e2]
  have hbad := hd i hi rfl
  rw [cellLo_eq lo hi (hb i).2.1 (hse i hi).1, cellLo_eq up hi (hE i) (hse i hi).2] at hbad
  have hEm : EN i ≤ m.toNat := by have := (hb i).2.2; omega
  have hn := depthBadAt_nonneg F.Sh.2 (Lang.PF.rowsImpl f) _ _ _ _ _ hbad (SN i + u) (by omega) (by omega) hr
  obtain ⟨D, hD, hD2⟩ := hn
  refine ⟨?_, dn_depth d F.Sh.2 (Lang.PF.rowsImpl f) (by have := hE i; omega) hu (by omega) (by omega) hr hbad⟩
  simp only
  rw [hD, Int.toNat_natCast]
  have := hE i
  simp at hD2
  omega

/-- **`har` of `levels_children`**: the arity of node `t` in the `cellForest` is its shape row's `X` count (`arAt`). -/
theorem fix_ar {F : Lang.PF Obj true} {m : USize} {f : Lang.PF.Cols false F m} {n : Nat} {SN EN : Nat → Nat}
    {ds : Array Int} (hb : ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i)) :
    ∀ t < (cellNodes n SN fun i => EN i - SN i).length,
      ((cellForest F.Sh.2 (Lang.PF.rowsImpl f) ds n SN EN).getD t (0, 0)).2 =
        Lang.PF.arAt f ((cellNodes n SN fun i => EN i - SN i).getD t (0, 0)).2 := by
  have hsz : (Lang.PF.rowsImpl f).size = m.toNat := by rw [Lang.PF.rowsImpl_eq]; exact Array.size_ofFn
  intro t ht
  obtain ⟨i, u, hi, hu, hr, e1, e2⟩ := cellForest_entry F.Sh.2 (Lang.PF.rowsImpl f) ds n SN EN
    (fun i _ => by have := (hb i).2.2; omega) ht
  rw [e1, e2]
  have hm : SN i + u < m.toNat := by omega
  simp only [Lang.PF.arAt, hm, ↓reduceDIte]
  congr 1
  simp [Lang.PF.rowsImpl_eq]

/-- A cell bound's word as the natural it stands for (`Int64.toInt.toNat`); `0` past the column. -/
def cellWord {n : USize} (x : Arr .i64 n) (i : Nat) : Nat := ((ColB.rowsImpl (o := false) x)[i]?.getD 0).toInt.toNat

/-- A word whose `Int64` value is nonnegative is the `UInt64` of that value. -/
theorem word_of_toInt (w : UInt64) (h : 0 ≤ w.toInt64.toInt) : w = w.toInt64.toInt.toNat.toUInt64 := by
  have e : w.toInt64.toBitVec.toNat = w.toNat := rfl
  unfold Int64.toInt BitVec.toInt at *
  have hw := w.toNat_lt
  have : w.toNat < 2 ^ 63 := by split at h <;> omega
  split
  · simp [Nat.toUInt64] <;> omega
  · omega

theorem cellWord_get {n : USize} (x : Arr .i64 n) {i : Nat} (hi : i < n.toNat) :
    cellWord x i = (x.get ⟨i, hi⟩).toInt.toNat := by
  have e : (ColB.rowsImpl (o := false) x)[i]?.getD 0 = x.get ⟨i, hi⟩ := by
    rw [ColB.rowsImpl_eq]; simp [ColB.get, hi]
  rw [cellWord, e]

theorem cellWord_nil {n : USize} (x : Arr .i64 n) {i : Nat} (hi : ¬ i < n.toNat) : cellWord x i = 0 := by
  have e : (ColB.rowsImpl (o := false) x)[i]?.getD 0 = 0 := by
    rw [ColB.rowsImpl_eq]; simp [hi]
  rw [cellWord, e]; rfl

/-- A cell bound in `[0, m]` has its raw word equal to `cellWord`'s natural. -/
theorem cellWord_hse {n : USize} (x : Arr .i64 n) {i : Nat} (hi : i < n.toNat) (h : 0 ≤ (x.get ⟨i, hi⟩).toInt) :
    (raw .i64 n x.enc)[i]?.getD 0 = (cellWord x i).toUInt64 := by
  rw [cellWord_get x hi]
  have g := Arr.get_i64 x ⟨i, hi⟩
  rw [g] at h ⊢
  exact word_of_toInt _ h

/-- **`levels_children` from `WF` and `treeCheck` alone** (item 6): a `fix F` side that is `WFOn` (cell bounds `0 ≤ lo ≤ up ≤ m`)
and passes `treeCheck` has its cells `[cellWord lo i, cellWord up i)` read as the `DepthForest` `cellForest`; `hs` (the cell
widths sum below `2^63`) is the one hypothesis neither supplies. -/
theorem levels_wf {n m : USize} {lo up : Arr .i64 n} {d : Arr .i64 m} {F : Lang.PF Obj true}
    {S : Lang.PF.Cols false F m} {L : Levels} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (htc : ValsB.treeCheck (A := .fix F) (⟨m, lo, up, d, S⟩ : ValsB false (.fix F) n) (fun _ => true) = .ok ())
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (h : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L) :
    ∃ (g Fs : List Nat), g.Perm (List.range xs.length) ∧ L.T.toNat = xs.length ∧
      (∀ k, levelOf xs k = ((List.range xs.length).filter fun q => (xs.getD (g.getD q 0) (0, 0)).1 == k).map (g.getD · 0)) ∧
      (∀ a b, a ≤ b → b < xs.length → (xs.getD (g.getD a 0) (0, 0)).1 ≤ (xs.getD (g.getD b 0) (0, 0)).1) ∧
      L.nlev = Fs.length ∧ (∀ j (hj : j < Fs.length), (raw .i64 L.nlev.toUSize L.first)[j]?.getD 0 = Fs[j].toUInt64) ∧
      (∀ j (hj : j < Fs.length), Fs[j] < xs.length ∧ (xs.getD (g.getD Fs[j] 0) (0, 0)).1 = j ∧
        ∀ q < Fs[j], (xs.getD (g.getD q 0) (0, 0)).1 ≠ j) ∧
      (∀ q < xs.length, (xs.getD (g.getD q 0) (0, 0)).1 < Fs.length) ∧
      ∀ q < xs.length, (raw .i64 L.T L.lev)[q]?.getD 0 = (xs.getD (g.getD q 0) (0, 0)).1.toUInt64 ∧
        (raw .i64 L.T L.row)[q]?.getD 0 =
          ((cellNodes n.toNat SN fun i => EN i - SN i).getD (g.getD q 0) (0, 0)).2.toUInt64 ∧
        (raw .i64 L.T L.m)[q]?.getD 0 = (xs.getD (g.getD q 0) (0, 0)).2.toUInt64 ∧
        ∃ hj : (xs.getD (g.getD q 0) (0, 0)).1 < Fs.length, Fs[(xs.getD (g.getD q 0) (0, 0)).1] ≤ q ∧
          (raw .i64 L.T L.s)[q]?.getD 0 =
            ((List.range (q - Fs[(xs.getD (g.getD q 0) (0, 0)).1])).map fun i =>
              (xs.getD (g.getD (Fs[(xs.getD (g.getD q 0) (0, 0)).1] + i) 0) (0, 0)).2).sum.toUInt64 := by
  subst hxs
  obtain ⟨-, -, hbd, -, -⟩ := hwf
  have hb : ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i) := by
    intro i
    subst hSN hEN
    by_cases hi : i < n.toNat
    · have : 0 ≤ (lo.get ⟨i, hi⟩).toInt ∧ (lo.get ⟨i, hi⟩).toInt ≤ (up.get ⟨i, hi⟩).toInt ∧
          (up.get ⟨i, hi⟩).toInt ≤ (m.toNat : Int) := hbd ⟨i, hi⟩ trivial
      rw [cellWord_get lo hi, cellWord_get up hi]
      omega
    · rw [cellWord_nil lo hi, cellWord_nil up hi]; omega
  have hE : ∀ i, EN i < 2 ^ 63 := fun i => by have := hb i; omega
  have hse : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64 := by
    intro i hi
    subst hSN hEN
    have : 0 ≤ (lo.get ⟨i, hi⟩).toInt ∧ (lo.get ⟨i, hi⟩).toInt ≤ (up.get ⟨i, hi⟩).toInt ∧
        (up.get ⟨i, hi⟩).toInt ≤ (m.toNat : Int) := hbd ⟨i, hi⟩ trivial
    exact ⟨cellWord_hse lo hi (by omega), cellWord_hse up hi (by omega)⟩
  have hsz : (Lang.PF.rowsImpl S).size = m.toNat := by rw [Lang.PF.rowsImpl_eq]; exact Array.size_ofFn
  have hlen := cellForest_length F.Sh.2 (Lang.PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN
    (fun i _ => by have := (hb i).2.2; omega)
  exact levels_children hn63 hm63 hse hb hs (fix_forest htc hse (fun i => (hb i).2.1) hE) hlen
    (fun t ht => fix_dn htc hse hb hE t (hlen ▸ ht)) (fun t ht => fix_ar hb t (hlen ▸ ht)) h

end Rel
