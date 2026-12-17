module

public import Rel.RepTabDiv
public import Rel.RepWF

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The rows `splitAt`, `rsplitAt` (`Tab.splitIx`, `Rel/Run/Power.lean`): `Tab.WF` kept, and their meaning `splitOn`. A
kept row `i` of `X`, its cell `[SN, EN)` and its count word `kw` a nonneg `Int64` at most `EN - SN`, reads the cells
`[SN, C)` and `[C, EN)`, the cut `C` at `SN + kw` (`EN - kw` from the end). -/

namespace Rel
open Rel.Kernel Rel.Verify Enc

namespace Tab
variable {B : Obj}

theorem range'_split {s c e : Nat} (h1 : s ≤ c) (h2 : c ≤ e) :
    List.range' s (e - s) = List.range' s (c - s) ++ List.range' c (e - c) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, show s + a + b - s = a + b by omega, List.range'_append_1]

/-- The rows `splitIx r` keeps and what each reads (`atIx_holds`'s test with `≤` for `<`). -/
theorem splitIx_spec (r : Bool) {n m : USize} {lo up : ColB false .i64 n} {f : Vals B m} {k : ColB false .i64 n}
    {T : Tab (.prod (.arr B) .long) (.prod (.arr B) (.arr B))} (h : Tab.splitIx r (⟨m, lo, up, f⟩, k) = .ok T)
    (hX : Vals.WF (A := .prod (.arr B) .long) (⟨m, lo, up, f⟩, k)) :
    ∃ (M : USize) (K : Vals (.prod (.arr B) .long) M) (lM aM hM : Arr .i64 M) (SN EN : Nat → Nat) (kw : Nat → UInt64),
      T = ⟨M, K, (⟨m, lM, aM, f⟩, ⟨m, aM, hM, f⟩)⟩ ∧ m.toNat < 2 ^ 63 ∧
      (∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63) ∧ (∀ i : Fin n.toNat, EN i ≤ m.toNat) ∧
      (∀ i : Fin n.toNat, ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i =
        (List.range' (SN i) (EN i - SN i)).map fun x => if h : x < m.toNat then ValsB.row f ⟨x, h⟩ else B.dflt) ∧
      (∀ i : Fin n.toNat, ValsB.row (o := false) (A := .long) k i = (kw i).toInt64) ∧
      (∀ j : Fin M.toNat, ∃ i : Fin n.toNat, ((kw i).toNat < 2 ^ 63 ∧ (kw i).toNat ≤ EN i - SN i) ∧
        K.row j = ValsB.row (o := false) (A := .prod (.arr B) .long) (⟨m, lo, up, f⟩, k) i ∧
        (raw .i64 M lM.enc)[j.1]?.getD 0 = (SN i).toUInt64 ∧ (raw .i64 M aM.enc)[j.1]?.getD 0 = (if r then EN i - (kw i).toNat else SN i + (kw i).toNat).toUInt64 ∧
        (raw .i64 M hM.enc)[j.1]?.getD 0 = (EN i).toUInt64) ∧
      ∀ i : Fin n.toNat, ((kw i).toNat < 2 ^ 63 ∧ (kw i).toNat ≤ EN i - SN i) → ∃ j : Fin M.toNat,
        K.row j = ValsB.row (o := false) (A := .prod (.arr B) .long) (⟨m, lo, up, f⟩, k) i ∧
        (raw .i64 M lM.enc)[j.1]?.getD 0 = (SN i).toUInt64 ∧ (raw .i64 M aM.enc)[j.1]?.getD 0 = (if r then EN i - (kw i).toNat else SN i + (kw i).toNat).toUInt64 ∧
        (raw .i64 M hM.enc)[j.1]?.getD 0 = (EN i).toUInt64 := by
  dsimp only [Tab.splitIx] at h
  split at h; · cases h
  rename_i hb
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨le, hl, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ge, hg, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hwh, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨aM, haM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨lM, hlM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨hM, hhM, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨K, hK, h⟩ := h
  obtain rfl := Except.ok.inj h
  have hm63 : m.toNat < 2 ^ 63 := by omega
  obtain ⟨SN, EN, hw1, hb1, hrow⟩ := cellSpan_spec (fun i => hX.1.2.2.1 i trivial) hm63 f
  have hEN : ∀ i, EN i < 2 ^ 63 := fun i => by have := hb1 i; omega
  have hEm : ∀ i : Fin n.toNat, EN i ≤ m.toNat := fun i => by
    have h1 := (hX.1.2.2.1 i trivial).2.2
    rw [ColB.get_i64 up (Arr.flat up _), (hw1 i i.2).2, toInt64_toInt_nat (hEN i)] at h1
    omega
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (EN i - SN i).toUInt64 := fun i hi => by
    have es := (colMap_raw hw).2.2.2 i hi
    rw [(hw1 i hi).2, (hw1 i hi).1] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es]; exact (UInt64.ofNat_sub (hb1 i).1).symm
  -- row `i` is kept exactly when its count word is a nonneg `Int64` at most the cell's width
  have hcw : ∀ i < n.toNat, (raw .i64 n c)[i]?.getD 0 =
      if ((raw .i64 n k.enc)[i]?.getD 0).toNat < 2 ^ 63 ∧ ((raw .i64 n k.enc)[i]?.getD 0).toNat ≤ EN i - SN i
      then 1 else 0 := fun i hi => by
    have e1 := (colMap_raw hl).2.2.2 i hi
    have e2 := (colMap_post hg).2 i hi
    have e3 := (colMap_raw hc).2.2.2 i hi
    rw [hww i hi] at e1
    generalize (raw .i64 n k.enc)[i]?.getD 0 = a0 at e1 e2 ⊢
    have el : Op.eval .le a0 (EN i - SN i).toUInt64 =
        .ok (if decide (a0.toInt64 ≤ (EN i - SN i).toUInt64.toInt64) = true then 1 else 0) := rfl
    have eg : Op.eval .le 0 a0 = .ok (if decide ((0 : UInt64).toInt64 ≤ a0.toInt64) = true then 1 else 0) := rfl
    have ea : ∀ u v : UInt64, Op.eval .and u v = .ok (u &&& v) := fun _ _ => rfl
    rw [el, Except.ok.injEq] at e1
    rw [eg, Except.ok.injEq] at e2
    rw [ea, Except.ok.injEq] at e3
    rw [← e3, ← e1, ← e2]
    have hA := Verify.toInt_toInt64 a0
    have hE := toInt64_toInt_nat (show EN i - SN i < 2 ^ 63 by have := hb1 i; omega)
    have h0 : (0 : UInt64).toInt64.toInt = 0 := rfl
    simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, hE, h0]
    have h64 : a0.toNat < 2 ^ 64 := a0.toBitVec.isLt
    by_cases h1 : a0.toNat < 2 ^ 63
    all_goals simp only [h1, if_true, if_false] at hA
    all_goals repeat' split
    all_goals first | rfl | (exfalso; omega)
  obtain ⟨kw, hkw⟩ : ∃ kw : Nat → UInt64, ∀ i, kw i = (raw .i64 n k.enc)[i]?.getD 0 := ⟨_, fun _ => rfl⟩
  have hcw' : ∀ i < n.toNat, (raw .i64 n c)[i]?.getD 0 =
      if (kw i).toNat < 2 ^ 63 ∧ (kw i).toNat ≤ EN i - SN i then 1 else 0 := fun i hi => by rw [hkw, hcw i hi]
  have h2 : ∀ i < n.toNat, (raw .i64 n c)[i]?.getD 0 < 2 := fun i hi => by rw [hcw' i hi]; split <;> decide
  have hsz := whereCol_size hwh
  have hmem : ∀ y, (∃ j < M.toNat, ((raw .i64 M sel)[j]?.getD 0).toNat = y) ↔
      y < n.toNat ∧ (raw .i64 n c)[y]?.getD 0 ≠ 0 := fun y => by
    have hs : y ∈ ((raw .i64 M sel).toList.map UInt64.toNat) ↔
        y ∈ (List.range n.toNat).filter fun i => (raw .i64 n c)[i]?.getD 0 ≠ 0 := by rw [whereCol_spec hwh h2]
    rw [List.mem_iff_getElem] at hs
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.length_map,
      Array.length_toList, hsz, List.getElem_map, Array.getElem_toList] at hs
    rw [← hs]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [Array.getElem?_eq_getElem (by omega)]; rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by rw [Array.getElem?_eq_getElem (by omega)]; rfl⟩
  have haw : ∀ i < n.toNat, (kw i).toNat ≤ EN i - SN i → (raw .i64 n a.enc)[i]?.getD 0 = (if r then EN i - (kw i).toNat else SN i + (kw i).toNat).toUInt64 :=
    fun i hi hle => by
    have := hb1 i
    cases r <;> simp only [Bool.false_eq_true, if_true, if_false] at ha
    · have es := (colMap_raw (colArr_ok ha)).2.2.2 i hi
      rw [(hw1 i hi).1, ← hkw] at es; simp only [Op.eval, Except.ok.injEq] at es
      rw [← es]; simp only [Bool.false_eq_true, if_false]
      show UInt64.ofNat (SN i) + kw i = UInt64.ofNat (SN i + (kw i).toNat)
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    · have es := (colMap_raw (colArr_ok ha)).2.2.2 i hi
      rw [(hw1 i hi).2, ← hkw] at es; simp only [Op.eval, Except.ok.injEq] at es
      rw [← es]; simp only [if_true]
      show UInt64.ofNat (EN i) - kw i = UInt64.ofNat (EN i - (kw i).toNat)
      rw [UInt64.ofNat_sub (by omega), UInt64.ofNat_toNat]
  have hJ : ∀ j : Fin M.toNat, ∃ i : Fin n.toNat, ((raw .i64 M sel)[j.1]?.getD 0).toNat = i ∧
      ((kw i).toNat < 2 ^ 63 ∧ (kw i).toNat ≤ EN i - SN i) ∧
      K.row j = ValsB.row (o := false) (A := .prod (.arr B) .long) (⟨m, lo, up, f⟩, k) i ∧
      (raw .i64 M lM.enc)[j.1]?.getD 0 = (SN i).toUInt64 ∧ (raw .i64 M aM.enc)[j.1]?.getD 0 = (if r then EN i - (kw i).toNat else SN i + (kw i).toNat).toUInt64 ∧
      (raw .i64 M hM.enc)[j.1]?.getD 0 = (EN i).toUInt64 := by
    intro j
    obtain ⟨i, hi, hKi⟩ := ValsB.gather_row _ hK j
    obtain ⟨hin, hx⟩ := (hmem i).1 ⟨j.1, j.2, hi⟩
    have c' : (kw i).toNat < 2 ^ 63 ∧ (kw i).toNat ≤ EN i - SN i := by
      rw [hcw' i hin] at hx; split at hx <;> first | assumption | exact absurd rfl hx
    obtain ⟨i2, hi2, hs2⟩ := Arr.gather_raw lo hlM j
    obtain ⟨i3, hi3, hs3⟩ := Arr.gather_raw up hhM j
    obtain ⟨i4, hi4, hs4⟩ := Arr.gather_raw a haM j
    obtain rfl : i = i2 := Fin.ext (hi.symm.trans hi2)
    obtain rfl : i = i3 := Fin.ext (hi.symm.trans hi3)
    obtain rfl : i = i4 := Fin.ext (hi.symm.trans hi4)
    exact ⟨i, hi, c', hKi, hs2.trans (hw1 i i.2).1, hs4.trans (haw i i.2 c'.2), hs3.trans (hw1 i i.2).2⟩
  refine ⟨M, K, lM, aM, hM, SN, EN, kw, rfl, hm63, fun i => ⟨(hb1 i).1, (hb1 i).2.1⟩, hEm, hrow, fun i => ?_,
    fun j => ?_, fun i hk => ?_⟩
  · show ColB.get k i = _
    rw [ColB.get_i64 k (Arr.flat k _), hkw]
  · obtain ⟨i, -, hrest⟩ := hJ j; exact ⟨i, hrest⟩
  · obtain ⟨j, hj, hji⟩ := (hmem i).2 ⟨i.2, by rw [hcw' i i.2, if_pos hk]; decide⟩
    obtain ⟨i', hi', -, hrest⟩ := hJ ⟨j, hj⟩
    obtain rfl : i' = i := Fin.ext (by rw [← hi', hji])
    exact ⟨⟨j, hj⟩, hrest⟩

/-- **`splitIx r` keeps `Tab.WF`**: each kept cell `[SN, EN)` is cut at `SN ≤ C ≤ EN ≤ m` (`cell_wf_nat`). -/
theorem splitIx_wf {r : Bool} {n : USize} {X : Vals (.prod (.arr B) .long) n}
    {t : Tab (.prod (.arr B) .long) (.prod (.arr B) (.arr B))} (h : Tab.splitIx r X = .ok t) (hX : Vals.WF X) : t.WF := by
  obtain ⟨⟨m, lo, up, f⟩, k⟩ := X
  have hK : Vals.WF t.key := by
    dsimp only [Tab.splitIx] at h
    split at h; · cases h
    simp only [bind] at h
    repeat (rw [Except.bind_eq_ok'] at h; obtain ⟨_, _, h⟩ := h)
    obtain rfl := Except.ok.inj h
    exact Vals.gather_wf ‹_› hX
  have hV : Enc.Valid t.n (ColB.enc t.val.1.2.1) ∧ Enc.Valid t.n (ColB.enc t.val.1.2.2.1) ∧
      Enc.Valid t.n (ColB.enc t.val.2.2.2.1) := by
    dsimp only [Tab.splitIx] at h
    split at h; · cases h
    simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨le, hl, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨ge, hg, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨M, sel⟩, hwh, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨aM, haM, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨lM, hlM, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨hM, hhM, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨K, -, h⟩ := h
    obtain rfl := Except.ok.inj h
    exact ⟨ColB.valid_gathered (o := false) hlM, ColB.valid_gathered (o := false) haM,
      ColB.valid_gathered (o := false) hhM⟩
  obtain ⟨M, K, lM, aM, hM, SN, EN, kw, rfl, hm63, hb, hEm, -, -, hJ, -⟩ := splitIx_spec r h hX
  refine ⟨hK, ⟨trivial, trivial, fun j _ => ?_, hX.1.2.2.2.1, hV.1, hV.2.1⟩,
    ⟨trivial, trivial, fun j _ => ?_, hX.1.2.2.2.1, hV.2.1, hV.2.2⟩⟩ <;>
  · obtain ⟨i, ⟨-, hle⟩, -, hl, ha, hh⟩ := hJ j
    have := hb i; have := hEm i
    first
    | exact cell_wf_nat hl ha (by split <;> omega) (by split <;> omega) hm63
    | exact cell_wf_nat ha hh (by split <;> omega) (this) hm63

/-- **`splitIx r X` denotes `splitOn r`** at the `i64` count. -/
theorem splitIx_holds {r : Bool} {n : USize} {X : Vals (.prod (.arr B) .long) n}
    {T : Tab (.prod (.arr B) .long) (.prod (.arr B) (.arr B))} (h : Tab.splitIx r X = .ok T) (hX : Vals.WF X)
    (p : (Obj.prod (.arr B) .long).El) (q : (Obj.prod (.arr B) (.arr B)).El) :
    T.Holds p q ↔ (∃ i, X.row i = p) ∧ Lang.splitOn r B (.atom .i64) p q := by
  obtain ⟨⟨m, lo, up, f⟩, k⟩ := X
  obtain ⟨M, K, lM, aM, hM, SN, EN, kw, rfl, hm63, hb, hEm, hrow, hkv, hJ, hJ'⟩ := splitIx_spec r h hX
  let g : Nat → B.El := fun x => if h : x < m.toNat then ValsB.row f ⟨x, h⟩ else B.dflt
  have hV : ∀ (j : Fin M.toNat) (i : Fin n.toNat), (kw i).toNat ≤ EN i - SN i →
      (raw .i64 M lM.enc)[j.1]?.getD 0 = (SN i).toUInt64 → (raw .i64 M aM.enc)[j.1]?.getD 0 = (if r then EN i - (kw i).toNat else SN i + (kw i).toNat).toUInt64 →
      (raw .i64 M hM.enc)[j.1]?.getD 0 = (EN i).toUInt64 →
      ValsB.row (o := false) (A := .prod (.arr B) (.arr B)) (⟨m, lM, aM, f⟩, ⟨m, aM, hM, f⟩) j =
        ((List.range' (SN i) ((if r then EN i - (kw i).toNat else SN i + (kw i).toNat) - SN i)).map g, (List.range' (if r then EN i - (kw i).toNat else SN i + (kw i).toNat) (EN i - (if r then EN i - (kw i).toNat else SN i + (kw i).toNat))).map g) := by
    intro j i hle hl ha hh
    have := hb i; have := hEm i
    show (ValsB.row (o := false) (A := .arr B) ⟨m, lM, aM, f⟩ j, ValsB.row (o := false) (A := .arr B) ⟨m, aM, hM, f⟩ j) = _
    rw [Vals.row_cell lM aM f j hl ha (by split <;> omega) (by split <;> omega) hm63,
      Vals.row_cell aM hM f j ha hh (by split <;> omega) (by omega) hm63]
  have hcat : ∀ i : Fin n.toNat, (kw i).toNat ≤ EN i - SN i →
      ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i =
        (List.range' (SN i) ((if r then EN i - (kw i).toNat else SN i + (kw i).toNat) - SN i)).map g ++ (List.range' (if r then EN i - (kw i).toNat else SN i + (kw i).toNat) (EN i - (if r then EN i - (kw i).toNat else SN i + (kw i).toNat))).map g := by
    intro i hle; have := hb i
    rw [hrow i, ← List.map_append, ← range'_split (by split <;> omega) (by split <;> omega)]
  simp only [Tab.Holds]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    obtain ⟨i, ⟨h63, hle⟩, hKi, hl, ha, hh⟩ := hJ j
    rw [hKi, hV j i hle hl ha hh]
    refine ⟨⟨i, rfl⟩, hcat i hle, ?_⟩
    show _ = (ValsB.row (o := false) (A := .long) k i).toInt
    rw [hkv i, Verify.toInt_toInt64, if_pos h63]
    have := hb i
    cases r <;> simp only [Bool.false_eq_true, if_true, if_false, List.length_map, List.length_range'] <;> congr 1 <;> omega
  · rintro ⟨⟨i, rfl⟩, happ, hlen⟩
    change ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i = q.1 ++ q.2 at happ
    change (((if r then q.2 else q.1).length : Nat) : Int) = (ValsB.row (o := false) (A := .long) k i).toInt at hlen
    rw [hkv i] at hlen
    obtain ⟨h63, hkn⟩ := toInt64_nonneg (x := kw i) (by rw [← hlen]; exact Int.natCast_nonneg _)
    have hlen' : (if r then q.2 else q.1).length = (kw i).toNat := by rw [hkn] at hlen; exact_mod_cast hlen
    have htot := congrArg List.length happ
    rw [hrow i, List.length_map, List.length_range', List.length_append] at htot
    have hle : (kw i).toNat ≤ EN i - SN i := by cases r <;> simp only [Bool.false_eq_true, if_true, if_false] at hlen' <;> omega
    obtain ⟨j, hKi, hl, ha, hh⟩ := hJ' i ⟨h63, hle⟩
    refine ⟨j, hKi, ?_⟩
    rw [hV j i hle hl ha hh]
    rw [hcat i hle] at happ
    have := hb i
    have hl1 : ((List.range' (SN i) ((if r then EN i - (kw i).toNat else SN i + (kw i).toNat) - SN i)).map g).length = q.1.length := by
      cases r <;> simp only [Bool.false_eq_true, if_true, if_false, List.length_map, List.length_range'] at hlen' ⊢ <;> omega
    obtain ⟨e1, e2⟩ := List.append_inj happ hl1
    rw [e1, e2]

/-- **The rows `splitAt`, `rsplitAt` keep `Tab.WF`**: `splitIx_wf` at the `i64` count, no table elsewhere. -/
theorem splitRow_wf {r : Bool} {N : Obj} {n : USize} {X : Vals (.prod (.arr B) N) n}
    {t : Tab (.prod (.arr B) N) (.prod (.arr B) (.arr B))} (h : Tab.splitRow r X = .ok t) (hX : Vals.WF X) : t.WF := by
  cases N
  case atom a => cases a <;> first | exact splitIx_wf h hX | simp [Tab.splitRow] at h
  all_goals simp [Tab.splitRow] at h

/-- **The rows `splitAt`, `rsplitAt` on the pairs `X`** denote `splitOn`: `splitIx_holds`, no row at another object. -/
theorem splitRow_den {r : Bool} {N : Obj} {n : USize} {X : Vals (.prod (.arr B) N) n}
    {T : Tab (.prod (.arr B) N) (.prod (.arr B) (.arr B))} (h : Tab.splitRow r X = .ok T) (hX : Vals.WF X)
    (p : (Obj.prod (.arr B) N).El) (q : (Obj.prod (.arr B) (.arr B)).El) :
    T.Holds p q ↔ (∃ i, X.row i = p) ∧ Lang.splitOn r B N p q := by
  cases N
  case atom a => cases a <;> first | exact splitIx_holds h hX p q | simp [Tab.splitRow] at h
  all_goals simp [Tab.splitRow] at h

end Tab

end Rel
