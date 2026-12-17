module

public import Rel.Run.Div
public import Rel.Run.Fix
public import Rel.Run.Power
public import Rel.Run.List
public import Rel.Run.Bits
public import Rel.Run.Asc
public import Rel.RepCols
public import Rel.RepCanon
public import Rel.RepSetOps
public import Rel.RepTabCompBase
public import Rel.RepOrder

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `pack` keeps the rows and `Tab.WF` (`ValsB.pack_row`, `ValsB.pack_wf`, `Tab.pack_holds`), before `Tab.comp`'s
blocks (`Rel/RepTabComp.lean`) pack their accumulator. -/

namespace Rel
open  Rel.Kernel Rel.Verify Enc

variable {A B : Obj}

theorem Opt.filler_ne {t : QAtomicType} (hg : t ≠ .general) : Opt.filler t = none := by
  cases t <;> first | exact absurd rfl hg | rfl

/-- **An `arr` row whose words are in range**: `lo = a`, `hi = b` with `a ≤ b ≤ m < 2^63` read the payload rows
`[a, b)`. -/
theorem Vals.row_cell {B : Obj} {n m : USize} (lo hi : ColB false .i64 n) (f : Vals B m) (i : Fin n.toNat) {a b : Nat}
    (ha : (raw .i64 n lo.enc)[i.1]?.getD 0 = a.toUInt64) (hb : (raw .i64 n hi.enc)[i.1]?.getD 0 = b.toUInt64)
    (hab : a ≤ b) (hbm : b ≤ m.toNat) (hm : m.toNat < 2 ^ 63) :
    ValsB.row (o := false) (A := .arr B) ⟨m, lo, hi, f⟩ i =
      (List.range' a (b - a)).map fun k => if h : k < m.toNat then ValsB.row f ⟨k, h⟩ else B.dflt := by
  have hc : 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧ (hi.get i).toInt ≤ (m.toNat : Int) := by
    simp only [ColB.get_i64 lo (Arr.flat lo _), ColB.get_i64 hi (Arr.flat hi _), ha, hb, toInt64_toInt_nat (show a < 2 ^ 63 by omega),
      toInt64_toInt_nat (show b < 2 ^ 63 by omega)]; omega
  have hu : (i.1.toUInt64).toNat = i.1 := by
    have := i.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
  rw [ValsB.row_arr i (Arr.flat lo i) (Arr.flat hi i) hc]
  simp only [cellStart, cellLen, hu, ha, hb, toInt64_toInt_nat (show a < 2 ^ 63 by omega),
    toInt64_toInt_nat (show b < 2 ^ 63 by omega)]
  congr 2 <;> omega

/-- **`Vals.row_cell` for a cell that may lie past the payload**: `a ≤ b` with `b ≤ m` or `a = b`, the empty cell
being read empty wherever it lies (`uncat`'s split of a cell `cellSpan` clamped). -/
theorem Vals.row_span {B : Obj} {n m : USize} (lo hi : ColB false .i64 n) (f : Vals B m) (i : Fin n.toNat) {a b : Nat}
    (ha : (raw .i64 n lo.enc)[i.1]?.getD 0 = a.toUInt64) (hb : (raw .i64 n hi.enc)[i.1]?.getD 0 = b.toUInt64)
    (hab : a ≤ b) (hbm : b ≤ m.toNat ∨ a = b) (h63 : a < 2 ^ 63) (hm : m.toNat < 2 ^ 63) :
    ValsB.row (o := false) (A := .arr B) ⟨m, lo, hi, f⟩ i =
      (List.range' a (b - a)).map fun k => if h : k < m.toNat then ValsB.row f ⟨k, h⟩ else B.dflt := by
  rcases hbm with hbm | rfl
  · exact Vals.row_cell lo hi f i ha hb hab hbm hm
  rw [Vals.row_empty i (by rw [ColB.get_i64 lo (Arr.flat lo _), ColB.get_i64 hi (Arr.flat hi _)]; rw [ha, hb]), Nat.sub_self, List.range'_zero, List.map_nil]

/-- **A cell `Vals.WF` admits reads as `[SN, EN)`** (`0 ≤ lo ≤ hi ≤ m`, so no clamp): `lo = SN`, `hi = EN` as
words, and the row is the payload rows `[SN, EN)`, so `SN ≤ EN`, and `EN ≤ m` or the cell is empty. -/
theorem cellSpan_spec {B : Obj} {n m : USize} {lo up : ColB false .i64 n}
    (hc : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (up.get i).toInt ∧
      (up.get i).toInt ≤ (m.toNat : Int))
    (hm63 : m.toNat < 2 ^ 63) (f : Vals B m) :
    ∃ SN EN : Nat → Nat, (∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64) ∧
      (∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i)) ∧
      ∀ i : Fin n.toNat, ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i =
        (List.range' (SN i) (EN i - SN i)).map fun k => if h : k < m.toNat then ValsB.row f ⟨k, h⟩ else B.dflt := by
  obtain ⟨Lf, hLf⟩ : ∃ F : Nat → Int, ∀ i, F i = ((raw .i64 n lo.enc)[i]?.getD 0).toInt64.toInt := ⟨_, fun _ => rfl⟩
  obtain ⟨Hf, hHf⟩ : ∃ F : Nat → Int, ∀ i, F i = ((raw .i64 n up.enc)[i]?.getD 0).toInt64.toInt := ⟨_, fun _ => rfl⟩
  obtain ⟨SN, hSN⟩ : ∃ F : Nat → Nat, ∀ i, F i = (Lf i).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨EN, hEN⟩ : ∃ F : Nat → Nat, ∀ i, F i = max (min (Hf i).toNat m.toNat) (SN i) := ⟨_, fun _ => rfl⟩
  have hL63 : ∀ i, Lf i < 2 ^ 63 := fun i => by
    rw [hLf, Verify.toInt_toInt64]; have := ((raw .i64 n lo.enc)[i]?.getD 0).toNat_lt; split <;> omega
  have hcw : ∀ i < n.toNat, 0 ≤ Lf i ∧ Lf i ≤ Hf i ∧ Hf i ≤ m.toNat := fun i hi => by
    have := hc ⟨i, hi⟩; rw [ColB.get_i64 lo (Arr.flat lo _), ColB.get_i64 up (Arr.flat up _)] at this; rw [hLf, hHf]; exact this
  have hsw : ∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 := fun i hi => by
    obtain ⟨-, hv⟩ := toInt64_nonneg (x := (raw .i64 n lo.enc)[i]?.getD 0) (by rw [← hLf]; exact (hcw i hi).1)
    rw [← hLf] at hv; rw [hSN, hv, Int.toNat_natCast]; exact UInt64.ofNat_toNat.symm
  have hew : ∀ i < n.toNat, (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64 := fun i hi => by
    obtain ⟨-, hv⟩ := toInt64_nonneg (x := (raw .i64 n up.enc)[i]?.getD 0) (by rw [← hHf]; have := hcw i hi; omega)
    rw [← hHf] at hv; have := hcw i hi
    rw [show EN i = ((raw .i64 n up.enc)[i]?.getD 0).toNat by rw [hEN, hSN]; omega]; exact UInt64.ofNat_toNat.symm
  refine ⟨SN, EN, fun i hi => ⟨hsw i hi, hew i hi⟩, fun i => ⟨by rw [hEN]; omega,
    by rw [hSN]; have := hL63 i; omega, by rw [hEN]; omega⟩, fun i => ?_⟩
  have hi : (i.1.toUInt64).toNat = i.1 := by
    have := i.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
  rw [ValsB.row_arr i (Arr.flat lo i) (Arr.flat up i) (hc i)]
  simp only [cellStart, cellLen, hi, ← hLf, ← hHf]
  have := hcw i i.2
  rw [show (Lf i).toNat = SN i by rw [hSN], show (Hf i).toNat - SN i = EN i - SN i by rw [hEN, hSN]; omega]

/-- **The start of a cell `Vals.WF` admits is at most `m`**: `0 ≤ lo ≤ hi ≤ m`. -/
theorem cellSpan_start_le {n m : USize} {lo up : ColB false .i64 n}
    (hc : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (up.get i).toInt ∧
      (up.get i).toInt ≤ (m.toNat : Int)) (i : Fin n.toNat) : ((raw .i64 n lo.enc)[i.1]?.getD 0).toNat ≤ m.toNat := by
  have hl := hc i
  rw [ColB.get_i64 lo (Arr.flat lo _), ColB.get_i64 up (Arr.flat up _)] at hl
  obtain ⟨-, hv⟩ := toInt64_nonneg (x := (raw .i64 n lo.enc)[i.1]?.getD 0) hl.1
  omega

/-- **The non-empty cells** (`uncons`, `unsnoc`): `whereCol` of `lo < hi` on cells `Vals.WF` admits lists exactly
the cells `[SN, EN)` with `SN < EN`. -/
theorem cellSpan_where {B : Obj} {n m M : USize} {lo up : ColB false .i64 n} {lt sel : Enc}
    (h : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (up.get i).toInt ∧
      (up.get i).toInt ≤ (m.toNat : Int))
    (hlt : colMap .lt n lo.enc up.enc = .ok lt) (hw : whereCol n lt = .ok (M, sel))
    (hm63 : m.toNat < 2 ^ 63) (f : Vals B m) :
    ∃ SN EN : Nat → Nat, (∀ i < n.toNat, (raw .i64 n lo.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n up.enc)[i]?.getD 0 = (EN i).toUInt64) ∧
      (∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i)) ∧
      (∀ i : Fin n.toNat, ValsB.row (o := false) (A := .arr B) ⟨m, lo, up, f⟩ i =
        (List.range' (SN i) (EN i - SN i)).map fun k => if h : k < m.toNat then ValsB.row f ⟨k, h⟩ else B.dflt) ∧
      (∀ k < M.toNat, ((raw .i64 M sel)[k]?.getD 0).toNat < n.toNat ∧
        SN ((raw .i64 M sel)[k]?.getD 0).toNat < EN ((raw .i64 M sel)[k]?.getD 0).toNat) ∧
      ∀ i < n.toNat, SN i < EN i → ∃ k < M.toNat, ((raw .i64 M sel)[k]?.getD 0).toNat = i := by
  obtain ⟨SN, EN, hse, hb, hrow⟩ := cellSpan_spec h hm63 f
  have ltw : ∀ i < n.toNat, (raw .i64 n lt)[i]?.getD 0 = if SN i < EN i then 1 else 0 := by
    intro i hi
    have es : (Except.ok (if decide ((SN i).toUInt64.toInt64 < (EN i).toUInt64.toInt64) then (1 : UInt64) else 0) :
        Except String UInt64) = .ok ((raw .i64 n lt)[i]?.getD 0) := by
      have := (colMap_raw hlt).2.2.2 i hi
      rwa [(hse i hi).1, (hse i hi).2] at this
    rw [← Except.ok.inj es]
    have h1 := toInt64_toInt_nat (hb i).2.1
    have h2 := toInt64_toInt_nat (show EN i < 2 ^ 63 by have := hb i; omega)
    by_cases c : SN i < EN i <;> simp only [Int64.lt_iff_toInt_lt, h1, h2, Int.ofNat_lt, c, decide_true,
      decide_false, if_true, if_false, Bool.false_eq_true]
  have h2 : ∀ i < n.toNat, (raw .i64 n lt)[i]?.getD 0 < 2 := fun i hi => by rw [ltw i hi]; split <;> decide
  have hsz := whereCol_size hw
  have hmem : ∀ x, (∃ k < M.toNat, ((raw .i64 M sel)[k]?.getD 0).toNat = x) ↔
      x < n.toNat ∧ (raw .i64 n lt)[x]?.getD 0 ≠ 0 := fun x => by
    have hs : x ∈ ((raw .i64 M sel).toList.map UInt64.toNat) ↔
        x ∈ (List.range n.toNat).filter fun i => (raw .i64 n lt)[i]?.getD 0 ≠ 0 := by rw [whereCol_spec hw h2]
    rw [List.mem_iff_getElem] at hs
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.length_map,
      Array.length_toList, hsz, List.getElem_map, Array.getElem_toList] at hs
    rw [← hs]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by rw [Array.getElem?_eq_getElem (by omega)]; rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by rw [Array.getElem?_eq_getElem (by omega)]; rfl⟩
  refine ⟨SN, EN, hse, hb, hrow, fun k hk => ?_, fun i hi c => ?_⟩
  · obtain ⟨hn, hne⟩ := (hmem _).1 ⟨k, hk, rfl⟩
    rw [ltw _ hn] at hne
    exact ⟨hn, by split at hne <;> first | assumption | exact absurd rfl hne⟩
  · obtain ⟨k, hk, e⟩ := (hmem i).2 ⟨hi, by rw [ltw i hi, if_pos c]; decide⟩
    exact ⟨k, hk, e⟩

/-- **A cell `[a, b)` with `a ≤ b ≤ m`**, its bounds the words of the naturals `a` and `b`, `m` below `2^63`: the cell
clause of `Vals.WF`. -/
theorem cell_wf_nat {n m : USize} {lo hi : Arr .i64 n} {i : Fin n.toNat} {a b : Nat}
    (hlo : (raw .i64 n lo.enc)[i.1]?.getD 0 = a.toUInt64) (hhi : (raw .i64 n hi.enc)[i.1]?.getD 0 = b.toUInt64)
    (hab : a ≤ b) (hbm : b ≤ m.toNat) (hm : m.toNat < 2 ^ 63) :
    0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧ (hi.get i).toInt ≤ (m.toNat : Int) := by
  rw [Arr.get_i64, Arr.get_i64, hlo, hhi, toInt64_toInt_nat (by omega), toInt64_toInt_nat (by omega)]; omega

/-- **A one-source `scanArr .first` with no chains copies its source**: row `i` of the answer is row `i` of `P`. -/
theorem scanArr_first_word {n : USize} {P : Enc} {hs : kscanStream .first [(n, P)] [] [] = false} {y : Arr .i64 n}
    (h : scanArr .first false .i64 .i64 n none [(n, P)] [] [] hs = .ok y) (i : Nat) (hi : i < n.toNat) :
    (raw .i64 n y.enc)[i]? = some ((raw .i64 n P)[i]?.getD 0) := by
  unfold scanArr at h
  split at h
  · rename_i r hr
    cases h
    obtain ⟨-, -, hrow⟩ := kscan_first_chain hs hr
    obtain ⟨v, hc, ho⟩ := hrow i hi
    simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    exact ho
  · cases h

/-- **`Vals.cells` lays cell `i` out at `[Σ_{<i} w, Σ_{≤i} w)`** of its payload, as the words of `lo` and `hi`. -/
theorem Vals.cells_spec {B : Obj} {n T : USize} {w : Enc} {pay : Vals B T} {Y : Vals (.arr B) n}
    (hY : Vals.cells n w pay = .ok Y) (wN : Nat → Nat) (hw : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64)
    (hT : ((List.range n.toNat).map wN).sum ≤ T.toNat) (_hT63 : T.toNat < 2 ^ 63) :
    ∃ lo hi : Arr .i64 n, Y = ⟨T, lo, hi, pay⟩ ∧ ∀ i : Fin n.toNat,
      ((List.range i.1).map wN).sum + wN i.1 ≤ T.toNat ∧
      (raw .i64 n lo.enc)[i.1]?.getD 0 = ((List.range i.1).map wN).sum.toUInt64 ∧
      (raw .i64 n hi.enc)[i.1]?.getD 0 = (((List.range i.1).map wN).sum + wN i.1).toUInt64 := by
  simp only [Vals.cells, bind] at hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨P', hP', hY⟩ := hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨lo', hlo', hY⟩ := hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨hi', hhi', hY⟩ := hY
  cases hY
  have hP'w := colPrefix_add_sum hP' wN hw
  refine ⟨lo', hi', rfl, fun i => ?_⟩
  have hgS : ((List.range i.1).map wN).sum + wN i.1 ≤ ((List.range n.toNat).map wN).sum := by
    rw [← sum_range_succ']; exact sum_range_mono wN i.2
  refine ⟨by omega, ?_, ?_⟩
  · have es := (colMap_raw (colArr_ok hlo')).2.2.2 i.1 i.2
    rw [hP'w i.1 i.2, hw i.1 i.2, sum_range_succ'] at es; simp only [Op.eval, Except.ok.injEq] at es
    rw [← es, ← UInt64.ofNat_sub (by omega), Nat.add_sub_cancel]
  · rw [scanArr_first_word hhi' i.1 i.2, Option.getD_some, hP'w i.1 i.2]
    simp [List.range_succ]

/-- The bounds `Vals.cells` lays out are in the writers' layout: kernel answers (`colMap_valid`, `scanArr_valid`). -/
theorem Vals.cells_valid {B : Obj} {n T : USize} {w : Enc} {pay : Vals B T} {Y : Vals (.arr B) n}
    (hY : Vals.cells n w pay = .ok Y) : Enc.Valid n (ColB.enc Y.2.1) ∧ Enc.Valid n (ColB.enc Y.2.2.1) := by
  simp only [Vals.cells, bind] at hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨P', -, hY⟩ := hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨lo', hlo', hY⟩ := hY
  rw [Except.bind_eq_ok'] at hY; obtain ⟨hi', hhi', hY⟩ := hY
  cases hY
  exact ⟨colMap_valid (colArr_ok hlo'), scanArr_valid hhi'⟩

/-- **`Vals.cells` reads cell `i` as the payload rows `[Σ_{<i} w, Σ_{≤i} w)`** (`Vals.cells_spec`). -/
theorem Vals.cells_row {B : Obj} {n T : USize} {w : Enc} {pay : Vals B T} {Y : Vals (.arr B) n}
    (hY : Vals.cells n w pay = .ok Y) (wN : Nat → Nat) (hw : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64)
    (hT : ((List.range n.toNat).map wN).sum ≤ T.toNat) (hT63 : T.toNat < 2 ^ 63) (i : Fin n.toNat) :
    ValsB.row Y i = (List.range' ((List.range i.1).map wN).sum (wN i.1)).map
      fun k => if h : k < T.toNat then ValsB.row pay ⟨k, h⟩ else B.dflt := by
  obtain ⟨lo', hi', rfl, hb⟩ := Vals.cells_spec hY wN hw hT hT63
  obtain ⟨hgT, hlo, hhi⟩ := hb i
  rw [Vals.row_cell lo' hi' pay i hlo hhi (by omega) hgT hT63, Nat.add_sub_cancel_left]

/-- **`Vals.cells` keeps `Vals.WF`**: cell `i` is `[Σ_{<i} w, Σ_{≤i} w)`, inside the `T` payload rows the widths sum
to at most (`Vals.cells_spec`). -/
theorem Vals.cells_wf {B : Obj} {n T : USize} {w : Enc} {pay : Vals B T} {Y : Vals (.arr B) n}
    (hY : Vals.cells n w pay = .ok Y) (wN : Nat → Nat) (hw : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64)
    (hT : ((List.range n.toNat).map wN).sum ≤ T.toNat) (hT63 : T.toNat < 2 ^ 63) (hp : Vals.WF pay) : Vals.WF Y := by
  have hv := Vals.cells_valid hY
  obtain ⟨lo', hi', rfl, hb⟩ := Vals.cells_spec hY wN hw hT hT63
  refine ⟨trivial, trivial, fun i _ => ?_, hp, hv⟩
  obtain ⟨hgT, hlo, hhi⟩ := hb i
  exact cell_wf_nat hlo hhi (by omega) hgT hT63

/-- `Σ_{<k} wN ≤ k · c` where each `wN i` below `k` is at most `c`. -/
theorem sum_range_le_mul {wN : Nat → Nat} {c : Nat} : ∀ {k : Nat}, (∀ i < k, wN i ≤ c) →
    ((List.range k).map wN).sum ≤ k * c
  | 0, _ => by simp
  | k + 1, h => by
    have := h k (by omega); have := sum_range_le_mul (k := k) fun i hi => h i (by omega)
    rw [sum_range_succ', Nat.succ_mul]; omega

/-- **`cellSpan`'s widths**: word `i` of `e - s` is `EN i - SN i` (`cellSpan_spec`'s words), at most `m`. -/
theorem cellSpan_width {n m : USize} {s e : ColB false .i64 n} {w : Enc} {SN EN : Nat → Nat}
    (hse : ∀ i < n.toNat, (raw .i64 n s.enc)[i]?.getD 0 = (SN i).toUInt64 ∧
      (raw .i64 n e.enc)[i]?.getD 0 = (EN i).toUInt64)
    (hb : ∀ i, SN i ≤ EN i ∧ SN i < 2 ^ 63 ∧ (EN i ≤ m.toNat ∨ EN i = SN i)) (hw : colMap .sub n e.enc s.enc = .ok w) :
    ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (EN i - SN i).toUInt64 ∧ EN i - SN i ≤ m.toNat := fun i hi => by
  have es := (colMap_raw hw).2.2.2 i hi
  rw [(hse i hi).2, (hse i hi).1] at es; simp only [Op.eval, Except.ok.injEq] at es
  exact ⟨by rw [← es]; exact (UInt64.ofNat_sub (hb i).1).symm, by have := hb i; omega⟩

/-- **`Vals.cells` over the EXPAND of its own widths keeps `Vals.WF`** (`Vals.cells_wf`): each width at most `c` and
`n · c` below `2^63`, so the `T = Σ w` payload rows (`expand_spec`) hold every cell. -/
theorem Vals.cells_expand_wf {B : Obj} {n T : USize} {w G u : Enc} {pay : Vals B T} {Y : Vals (.arr B) n}
    (hex : expand n w = .ok (T, G, u)) (hY : Vals.cells n w pay = .ok Y) (c : Nat)
    (hc : ∀ i < n.toNat, ((raw .i64 n w)[i]?.getD 0).toNat ≤ c) (hnc : n.toNat * c < 2 ^ 63) (hn : n.toNat < 2 ^ 63)
    (hp : Vals.WF pay) : Vals.WF Y := by
  have hw : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = ((raw .i64 n w)[i]?.getD 0).toNat.toUInt64 :=
    fun _ _ => UInt64.ofNat_toNat.symm
  have hs := sum_range_le_mul hc
  have hT := (expand_spec hex _ hw (by omega) hn).1
  exact Vals.cells_wf hY _ hw (by omega) (by omega) hp

/-- **A payload laid out by the EXPANDed widths of `X`'s cells** (`ValsB.pack`, `Tab.map`): the cells `n w pay` over a
payload whose row `t` is `g` of `X`'s payload row at the gathered position `ix[t]` are `X`'s cells mapped by `g`; the
output element `d` of cell `i` is payload row `Σ_{<i} w + d` (`expand_spec`, `colPrefix_add_sum`), there `SN i + d`. -/
theorem Vals.cells_expand_row {A B : Obj} {n m : USize} {lo up : ColB false .i64 n} {f : Vals A m}
    {w G u sg ix : Enc} {T : USize} (hb : ¬2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat)
    (hse : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (up.get i).toInt ∧
      (up.get i).toInt ≤ (m.toNat : Int))
    (hw : colMap .sub n up.enc lo.enc = .ok w) (hex : expand n w = .ok (T, G, u))
    (hsg : kgather T G n lo.enc = .ok sg) (hix : colMap .add T sg u = .ok ix) (g : Fin n.toNat → A.El → B.El)
    {pay : Vals B T} (hp : ∀ t : Fin T.toNat, ∃ j : Fin m.toNat, ((raw .i64 T ix)[t.1]?.getD 0).toNat = j.1 ∧
      ∀ i : Fin n.toNat, ((raw .i64 T G)[t.1]?.getD 0).toNat = i.1 → ValsB.row pay t = g i (ValsB.row f j))
    {Y : Vals (.arr B) n} (hY : Vals.cells n w pay = .ok Y) (i : Fin n.toNat) :
    ValsB.row Y i = (ValsB.row (o := false) (A := .arr A) ⟨m, lo, up, f⟩ i).map (g i) := by
  have hm63 : m.toNat < 2 ^ 63 := by omega
  have hn63 : n.toNat < 2 ^ 63 := by omega
  have hnm : n.toNat * m.toNat < 2 ^ 63 := by omega
  obtain ⟨SN, EN, hse', hb1, hrow⟩ := cellSpan_spec hse hm63 f
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ i, F i = EN i - SN i := ⟨_, fun _ => rfl⟩
  have hww : ∀ i < n.toNat, (raw .i64 n w)[i]?.getD 0 = (wN i).toUInt64 := fun i hi => by
    rw [hwN]; exact (cellSpan_width hse' hb1 hw i hi).1
  have hwm : ∀ i, wN i ≤ m.toNat := fun i => by have := hb1 i; rw [hwN]; omega
  have hsn : ((List.range n.toNat).map wN).sum < 2 ^ 63 := by
    have := sum_range_le_mul (k := n.toNat) fun i _ => hwm i; omega
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hsn hn63
  have hgS : ((List.range i.1).map wN).sum + wN i.1 ≤ ((List.range n.toNat).map wN).sum := by
    rw [← sum_range_succ']; exact sum_range_mono wN i.2
  rw [Vals.cells_row hY wN hww (by omega) (by omega) i, hrow i, ← hwN, List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun d hd => ?_
  have hd' : d < wN i.1 := List.mem_range.mp hd
  have ht : ((List.range i.1).map wN).sum + d < T.toNat := by omega
  have hEm : SN i.1 + d < m.toNat := by have := hb1 i.1; rw [hwN] at hd'; omega
  simp only [Function.comp_apply, dif_pos ht, dif_pos hEm]
  obtain ⟨j, hj, hgj⟩ := hp ⟨_, ht⟩
  obtain ⟨hG, hu⟩ := hrun i.1 i.2 (((List.range i.1).map wN).sum + d) (by omega) (by omega)
  rw [hgj i (by rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)])]; congr 2; apply Fin.ext; rw [← hj]; dsimp only
  have es := (colMap_raw hix).2.2.2 _ ht
  rw [(kgather_word hsg lo.plain _ ht).2, hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), (hse' i.1 i.2).1, hu] at es
  simp only [Op.eval, Except.ok.injEq] at es
  rw [← es, ← UInt64.ofNat_add, Nat.add_sub_cancel_left,
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have := (hb1 i.1).2.1; have := hwm i.1; omega)]


/-- Row `i` of `x` where it is not owned is the null, read as `i64` min. -/
theorem ColB.get_unowned {n : USize} {P : Fin n.toNat → Prop} {x : Opt .i64 n} (hx : ColB.OwnedOn (o := true) x P)
    {i : Fin n.toNat} (hp : ¬P i) : (ColB.get (o := true) x i).toInt = -2 ^ 63 :=
  ColB.get_null (by rw [(hx i).2 hp]; exact Opt.filler_ne (by decide))


/-- **`big`** (`max lo lo` post `[(.and, 0), (.or, 0x7fff…)]`) has `lo`'s flag in every row and `i64` max in the
rows `lo` does not flag. -/
theorem Opt.bigOf {n : USize} (lo : Opt .i64 n) {big : Enc}
    (h : colMap .max n lo.enc lo.enc .i64 .i64 [] [(.and, 0), (.or, 0x7fffffffffffffff)] = .ok big) :
    Enc.WF .i64 n big ∧ ∀ i < n.toNat, (foRNuls n big)[i]? = (foRNuls n lo.enc)[i]? ∧
      ((foRNuls n lo.enc)[i]? = some 0 → (raw .i64 n big)[i]? = some 0x7fffffffffffffff) := by
  have hs : kscanStream .max [(n, lo.enc), (n, lo.enc)] [] [(.and, 0), (.or, 0x7fffffffffffffff)] = false := by
    simp [kscanStream]
  obtain ⟨hW, hrow⟩ := colMap_nul_row (b := .and) (fill := 0x8000000000000000) rfl (by simp [Op.eval]) lo.wf lo.wf hs h
    (.inl fun i _ _ hv => by
      -- the post chain ends in `or MAX`, which no `and`/`or` turns into MIN
      simp only [Op.eval, chain, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure, ite_self,
        UInt64.and_zero, UInt64.zero_or, UInt64.zero_and, UInt64.or_zero, Except.ok.injEq] at hv
      exact absurd hv (by decide))
  refine ⟨hW, fun i hi => ?_⟩
  obtain ⟨nl, h1, h2, h3⟩ := hrow i hi
  simp only [Op.eval, UInt64.and_self, Except.ok.injEq] at h1
  subst h1
  have hf := foRNuls_bit n lo.enc hi
  refine ⟨by rw [h2]; exact hf.symm, fun h0 => ?_⟩
  have hr0 : rdNul n lo.enc i = 0 := by simp [rdNul, h0]
  obtain ⟨w, hw, hv⟩ := h3 hr0
  simp only [Op.eval, chain, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, ite_self, UInt64.and_zero, UInt64.zero_or, UInt64.zero_and, UInt64.or_zero] at hv
  rw [hw, ← hv]

/-- `min` of a word with `i64` max is the word. -/
theorem min_big (r : UInt64) : (if Op.i r < Op.i 0x7fffffffffffffff then r else 0x7fffffffffffffff) = r := by
  split
  · rfl
  · rename_i hlt
    have h1 : ¬ (r.toInt64.toInt < (0x7fffffffffffffff : UInt64).toInt64.toInt) := fun hh =>
      hlt (Int64.lt_iff_toInt_lt.2 hh)
    have hM : ((0x7fffffffffffffff : UInt64).toInt64).toInt = 2 ^ 63 - 1 := by decide
    rw [hM] at h1
    have h2 := Verify.toInt_toInt64 r
    have h3 := UInt64.toNat_lt r
    apply UInt64.toNat_inj.1
    split at h2 <;> simp only [UInt64.toNat_ofNat] <;> omega

/-- A column `y` with the flags of the `i64` column `x` owns `x`'s rows. -/
theorem Opt.ownedOn_flags {n : USize} {P : Fin n.toNat → Prop} {x : Opt .i64 n} (hx : ColB.OwnedOn (o := true) x P)
    (y : Opt .i64 n) (hf : ∀ i : Fin n.toNat, (foRNuls n y.enc)[i.1]? = (foRNuls n x.enc)[i.1]?) :
    ColB.OwnedOn (o := true) y P := fun i => by
  constructor
  · intro hp h0
    have h1 := ColB.flag_of_owned (o := true) x hx i hp
    have h2 : y.isNul i = false := (Opt.isNul_eq_false y i).2 (by rw [hf i]; exact h1)
    rw [Opt.get_ne y i (by decide), h2] at h0; simp at h0
  · intro hp
    have h1 := ColB.flag_of_unowned x hx i hp
    have h2 : y.isNul i = true := by
      cases hh : y.isNul i
      · exact absurd (((hf i).symm.trans ((Opt.isNul_eq_false y i).1 hh)) : (foRNuls n x.enc)[i.1]? = some 0) h1
      · rfl
    rw [Opt.get_ne y i (by decide), h2]; simp [Opt.filler_ne (by decide : QAtomicType.i64 ≠ .general)]

/-- **`Opt.maskWith big x`** answers `x`'s words under `big`'s flags: row `i` is flagged as `big`, and where `big` is no
null (reading `i64` max, as `Opt.bigOf` gives) it reads `x`'s long (a MIN of `x` there is the writer's error). -/
theorem Opt.maskWith_get {n : USize} {big : Enc} (hbW : Enc.WF .i64 n big)
    (hbw : ∀ i < n.toNat, (foRNuls n big)[i]? = some 0 → (raw .i64 n big)[i]? = some 0x7fffffffffffffff)
    {x : Arr .i64 n} {y : Opt .i64 n} (h : Opt.maskWith big x = .ok y) (i : Fin n.toNat) :
    (foRNuls n y.enc)[i.1]? = (foRNuls n big)[i.1]? ∧
      ((foRNuls n big)[i.1]? = some 0 → ColB.get (o := true) y i = x.get i) := by
  obtain ⟨c, hk⟩ := scanOpt_ok h
  have he : colMap .min n big x.enc = .ok y.enc := by
    simp [colMap, (kscan_noMin hk).1, bind, Except.bind, pure, Except.pure]
  have hs : kscanStream .min [(n, big), (n, x.enc)] [] [] = false := by simp [kscanStream]
  have hx0 : ∀ j < n.toNat, rdNul n x.enc j = 0 := fun j hj => by
    unfold rdNul; rw [show (foRNuls n x.enc)[j]? = some 0 from Arr.flat x ⟨j, hj⟩]; rfl
  obtain ⟨hW, hrow⟩ := colMap_nul_row (op := .min) (b := .or) (fill := 0x7fffffffffffffff) rfl (by simp [Op.eval])
    hbW x.wf hs he (by
      by_cases hN : hasNul big = true
      · -- beside a null the checked call (`noMin`) wrote no MIN into a non-null row
        obtain ⟨out, nl, -, -, -, -, -, p, ps, hes, hr⟩ := kscan_nul_row (b := .or) (fill := 0x7fffffffffffffff)
          (noMin := true) rfl (by decide : (QAtomicType.i64).width = some 8) (by decide) hs
          (by simp [hbW, x.wf]) ⟨(n, big), by simp, hN⟩ hk
        simp only [List.cons.injEq] at hes; obtain ⟨rfl, rfl⟩ := hes
        refine .inl fun j hj hb hv => ?_
        obtain ⟨h1, h2, -, h4⟩ := hr j hj
        simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure] at h1 h2
        refine h4 rfl (Except.ok.inj (h2.symm.trans hb)) ?_
        rw [Except.ok.inj (h1.symm.trans hv)]; rfl
      · refine .inr fun j hj => ?_
        have hs' : j < (foRNuls n big).size := by rw [foRNuls_size]; exact hj
        have hb0 : rdNul n big j = 0 := by
          rw [hasNul_flags hbW] at hN
          unfold rdNul
          rw [Array.getElem?_eq_getElem hs', Option.getD_some]
          exact Classical.byContradiction fun c => hN (Array.any_eq_true.2 ⟨j, hs', by simpa using c⟩)
        rw [hb0, hx0 j hj]; rfl)
  obtain ⟨nl, h1, h2, h3⟩ := hrow i.1 i.2
  have hx0 := hx0 i.1 i.2
  rw [hx0] at h1
  simp only [Op.eval, UInt64.or_zero, Except.ok.injEq] at h1
  subst h1
  have hf := foRNuls_bit n big i.2
  refine ⟨by rw [h2]; exact hf.symm, fun h0 => ?_⟩
  have hr0 : rdNul n big i.1 = 0 := by simp [rdNul, h0]
  obtain ⟨w, hw, hv⟩ := h3 hr0
  have hrb := hbw i.1 i.2 h0
  have hfy : (foRNuls n y.enc)[i.1]? = some 0 := by rw [h2, hr0]; rfl
  simp only [rdFill, hr0, hx0, bne_self_eq_false, Bool.false_eq_true, if_false, hrb, Option.getD_some, Op.eval, chain,
    List.foldlM_nil, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hv
  rw [min_big] at hv
  have hg := ColB.get_i64 (o := true) y hfy
  rw [hg, Arr.get_i64]
  show ((raw .i64 n y.enc)[i.1]?.getD 0).toInt64 = ((raw .i64 n x.enc)[i.1]?.getD 0).toInt64
  rw [hw, Option.getD_some, hv]

/-- **`Vals.cells` over the EXPAND of the widths of dense cells keeps `Vals.WF`** (`ValsB.pack`): the cells `[lo, up)`
(`cellSpan_spec`) have widths at most `m` (`cellSpan_width`), `n · m` below `2^63`. -/
theorem Vals.cells_dense_wf {B : Obj} {n m : USize} {lo up : Arr .i64 n} {f : Vals B m} {w G u : Enc} {T : USize}
    {pay : Vals B T} {Y : Vals (.arr B) n} (hb : ¬2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat)
    (hse : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (up.get i).toInt ∧
      (up.get i).toInt ≤ (m.toNat : Int))
    (hw : colMap .sub n up.enc lo.enc = .ok w) (hex : expand n w = .ok (T, G, u))
    (hY : Vals.cells n w pay = .ok Y) (hp : Vals.WF pay) : Vals.WF Y := by
  have hm63 : m.toNat < 2 ^ 63 := by omega
  obtain ⟨SN, EN, hse', hb1, -⟩ := cellSpan_spec hse hm63 f
  refine Vals.cells_expand_wf hex hY m.toNat (fun i hi => ?_) (by omega) (by omega) hp
  obtain ⟨e1, b1⟩ := cellSpan_width hse' hb1 hw i hi
  rw [e1, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; exact b1

/-- **`ValsB.pack` keeps every owned row**: where a payload is cut (`o = false`, every row owned), cell `i`
(`[SN, EN)`, `cellSpan_spec`) is laid out at `[Σ_{<i} w, Σ_{≤i} w)` (`Vals.cells`), whose row `Σ_{<i} w + d` is
gathered from payload row `SN + d` (`Vals.cells_expand_row` at `g = id`); a summand keeps its cells and packs its
payload. -/
theorem ValsB.pack_row {k : Nat} : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) → {y : ValsB o A n} →
    ValsB.pack k x = .ok y → {P : Fin n.toNat → Prop} → ValsB.WFOn x P → (o = false → ∀ i, P i) →
    ∀ i, P i → ValsB.row y i = ValsB.row x i
  | _, .atom _, _, x, _, h, _, _, _, i, _ => by
    simp only [ValsB.pack, pure, Except.pure, Except.ok.injEq] at h; cases h; rfl
  | _, .fix _, _, x, _, h, _, _, _, i, _ => by
    simp only [ValsB.pack, pure, Except.pure, Except.ok.injEq] at h; cases h; rfl
  | _, .prod _ _, _, x, _, h, _, wx, hall, i, hi => by
    simp only [ValsB.pack, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i y1 h1
    split at h; · cases h
    rename_i y2 h2
    cases h
    simp only [ValsB.row, ValsB.pack_row x.1 h1 wx.1 hall i hi, ValsB.pack_row x.2 h2 wx.2 hall i hi]
  | _, .sum _ _, _, s, _, h, _, wx, _, i, hi => by
    rcases hv : s.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> simp only [ValsB.pack, hv] at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; cases h; rfl
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i x' h1
    split at h; · cases h
    rename_i y' h2
    cases h
    simp only [ValsB.WFOn, hv] at wx
    simp only [ValsB.row, ValsB.view_ofGen, hv, sumRowOf]
    cases ht : tag.get i
    · simp only [Bool.false_eq_true, ↓reduceIte, ValsB.pack_row x h1 wx.2.1 (fun h => nomatch h) i ⟨hi, ht⟩]
    · simp only [↓reduceIte, ValsB.pack_row y h2 wx.2.2 (fun h => nomatch h) i ⟨hi, ht⟩]
  | true, .arr B, n, ⟨m, lo, up, f⟩, y, h, P, wx, _, i, hp => by
    simp only [ValsB.pack] at h
    split at h; · cases h
    rename_i hb
    simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨s, hs, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨e, he, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
    obtain ⟨_, -, h⟩ := Except.bind_eq_ok'.1 h
    split at h
    case isFalse =>
      rw [Except.bind_eq_ok'] at h; obtain ⟨f', hf', h⟩ := h
      cases h
      have e : ValsB.row f' = ValsB.row f :=
        funext fun j => ValsB.pack_row f hf' wx.2.2.2.1 (fun _ _ => trivial) j trivial
      simp only [ValsB.row, e]
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨sg, hsg, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨g', hg', h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨p, hpk, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T', lo', hi', f'⟩, hY, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨big, hbig, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨y1, h1, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨y2, h2, h⟩ := h
    cases h
    obtain ⟨sA, rfl, hsA⟩ := Opt.maxConst lo hz hs
    obtain ⟨eA, rfl, heA⟩ := Opt.maxConst up hz he
    simp only [show ((0 : UInt64).toInt64).toInt = 0 by decide] at hsA heA
    have hge : ∀ i : Fin n.toNat, P i → (sA.get i).toInt = (ColB.get (o := true) lo i).toInt ∧
        (eA.get i).toInt = (ColB.get (o := true) up i).toInt := fun i hp => by
      have := wx.2.2.1 i hp
      rw [hsA i, heA i]; omega
    have hse : ∀ i : Fin n.toNat, 0 ≤ (sA.get i).toInt ∧ (sA.get i).toInt ≤ (eA.get i).toInt ∧
        (eA.get i).toInt ≤ (m.toNat : Int) := fun i => by
      by_cases hp : P i
      · have := wx.2.2.1 i hp; rw [hsA i, heA i]; omega
      · rw [hsA i, heA i, ColB.get_unowned wx.1 hp, ColB.get_unowned wx.2.1 hp]; omega
    obtain ⟨hbW, hbk⟩ := Opt.bigOf lo hbig
    have hbw : ∀ j < n.toNat, (foRNuls n big)[j]? = some 0 → (raw .i64 n big)[j]? = some 0x7fffffffffffffff :=
      fun j hj h0 => (hbk j hj).2 ((hbk j hj).1.symm.trans h0)
    have hb0 : (foRNuls n big)[i.1]? = some 0 := by
      rw [(hbk i.1 i.2).1]; exact ColB.flag_of_owned (o := true) lo wx.1 i hp
    have e3 : ColB.get (o := true) y1 i = ColB.get (o := false) lo' i := (Opt.maskWith_get hbW hbw h1 i).2 hb0
    have e4 : ColB.get (o := true) y2 i = ColB.get (o := false) hi' i := (Opt.maskWith_get hbW hbw h2 i).2 hb0
    have e1 : (ColB.get (o := false) sA i).toInt = (ColB.get (o := true) lo i).toInt := (hge i hp).1
    have e2 : (ColB.get (o := false) eA i).toInt = (ColB.get (o := true) up i).toInt := (hge i hp).2
    have hr := Vals.cells_expand_row (lo := sA) (up := eA) (f := f) hb hse hw hex hsg hix (fun _ => id) (fun t => by
      obtain ⟨j, hj, hgj⟩ := ValsB.gather_row f hg' t
      exact ⟨j, hj, fun _ _ => (ValsB.pack_row g' hpk (Vals.gather_wf hg' wx.2.2.2.1)
        (fun _ _ => trivial) t trivial).trans hgj⟩)
      hY i
    simp only [ValsB.row, sliceRows, e1, e2, e3, e4, List.map_id] at hr ⊢
    exact hr
  | false, .arr B, n, ⟨m, lo, up, f⟩, y, h, _, wx, hall, i, _ => by
    have hse := fun i => wx.2.2.1 i (hall rfl i)
    simp only [ValsB.pack] at h
    split at h; · cases h
    rename_i hb
    simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
    obtain ⟨_, -, h⟩ := Except.bind_eq_ok'.1 h
    split at h
    case isFalse =>
      rw [Except.bind_eq_ok'] at h; obtain ⟨f', hf', h⟩ := h
      cases h
      have e : ValsB.row f' = ValsB.row f :=
        funext fun j => ValsB.pack_row f hf' wx.2.2.2.1 (fun _ _ => trivial) j trivial
      simp only [ValsB.row, e]
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨sg, hsg, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨g', hg', h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨p, hp, h⟩ := h
    rw [Vals.cells_expand_row hb hse hw hex hsg hix (fun _ => id) (fun t => by
      obtain ⟨j, hj, hgj⟩ := ValsB.gather_row f hg' t
      exact ⟨j, hj, fun _ _ => (ValsB.pack_row g' hp (Vals.gather_wf hg' wx.2.2.2.1)
        (fun _ _ => trivial) t trivial).trans hgj⟩)
      h i, List.map_id]
  | o, .set B, _, x, y, h, _, wx, hall, i, hi => by
    have ha : ValsB.pack (A := .arr B) k x = .ok y := by
      cases o <;> simpa only [ValsB.pack] using h
    have wa : ValsB.WFOn (A := .arr B) x _ := ⟨wx.1, wx.2.1, wx.2.2.1, wx.2.2.2.1, wx.2.2.2.2.2⟩
    exact congrArg (Obj.setRd B) (ValsB.pack_row (A := .arr B) x ha wa hall i hi)
  | o, .vec j B, _, x, y, h, _, wx, hall, i, hi => by
    have ha : ValsB.pack (A := .arr B) k x = .ok y := by
      cases o <;> simpa only [ValsB.pack] using h
    have wa : ValsB.WFOn (A := .arr B) x _ := ⟨wx.1, wx.2.1, wx.2.2.1, wx.2.2.2.1, wx.2.2.2.2.2⟩
    exact congrArg (Obj.vecRd j B) (ValsB.pack_row (A := .arr B) x ha wa hall i hi)
  | o, .nonEmpty B, _, x, y, h, _, wx, hall, i, hi => by
    have ha : ValsB.pack (A := .arr B) k x = .ok y := by
      cases o <;> simpa only [ValsB.pack] using h
    have wa : ValsB.WFOn (A := .arr B) x _ := ⟨wx.1, wx.2.1, wx.2.2.1, wx.2.2.2.1, wx.2.2.2.2.2⟩
    exact congrArg (Obj.nonEmptyRd B) (ValsB.pack_row (A := .arr B) x ha wa hall i hi)
  | o, .bag B, _, x, y, h, _, wx, hall, i, hi => by
    have ha : ValsB.pack (A := .arr B) k x = .ok y := by
      cases o <;> simpa only [ValsB.pack] using h
    exact congrArg Multiset.ofList (ValsB.pack_row (A := .arr B) x ha ⟨wx.1, wx.2.1, wx.2.2.1, wx.2.2.2.1, wx.2.2.2.2.2⟩ hall i hi)
  | _, .one, _, _, _, _, _, _, _, _, _ => rfl
termination_by _ A => 2 * sizeOf A + (if A matches .set _ | .nonEmpty _ | .vec _ _ | .bag _ then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals (try split) <;> (try simp only [Bool.false_eq_true, ↓reduceIte, Obj.set.sizeOf_spec, Obj.nonEmpty.sizeOf_spec, Obj.vec.sizeOf_spec, Obj.bag.sizeOf_spec]) <;> omega

/-- **`ValsB.pack` keeps `ValsB.WFOn`**: a cut payload (`o = false`, every row owned) is the input's gathered and
packed, laid out by `Vals.cells` over the EXPAND of the cells' own widths, each at most `m` (`cellSpan_width`,
`Vals.cells_expand_wf`); a summand keeps its tag and cells and packs its payload. -/
theorem ValsB.pack_wf {k : Nat} : {o : Bool} → {A : Obj} → {n : USize} → {x y : ValsB o A n} → ValsB.pack k x = .ok y →
    {P : Fin n.toNat → Prop} → ValsB.WFOn x P → (o = false → ∀ i, P i) → ValsB.WFOn y P
  | _, .atom _, _, _, _, h, _, hx, _ => by
    simp only [ValsB.pack, pure, Except.pure, Except.ok.injEq] at h; cases h; exact hx
  | _, .one, _, _, _, _, _, _, _ => trivial
  | _, .fix _, _, _, _, h, _, hx, _ => by
    simp only [ValsB.pack, pure, Except.pure, Except.ok.injEq] at h; cases h; exact hx
  | _, .prod _ _, _, x, _, h, _, hx, hall => by
    simp only [ValsB.pack, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i y1 h1
    split at h; · cases h
    rename_i y2 h2
    cases h; exact ⟨ValsB.pack_wf h1 hx.1 hall, ValsB.pack_wf h2 hx.2 hall⟩
  | _, .sum _ _, _, s, _, h, _, hx, _ => by
    rcases hv : s.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> simp only [ValsB.pack, hv] at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; cases h; exact hx
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i x' h1
    split at h; · cases h
    rename_i y' h2
    cases h
    simp only [ValsB.WFOn, hv] at hx
    simp only [ValsB.WFOn, ValsB.view_ofGen]
    exact ⟨hx.1, ValsB.pack_wf h1 hx.2.1 (fun h => nomatch h), ValsB.pack_wf h2 hx.2.2 (fun h => nomatch h)⟩
  | true, .arr B, n, ⟨m, lo, up, f⟩, y, h, P, hx, _ => by
    simp only [ValsB.pack] at h
    split at h; · cases h
    rename_i hb
    simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨s, hs, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨e, he, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
    obtain ⟨_, -, h⟩ := Except.bind_eq_ok'.1 h
    split at h
    case isFalse =>
      rw [Except.bind_eq_ok'] at h; obtain ⟨f', hf', h⟩ := h
      cases h; exact ⟨hx.1, hx.2.1, hx.2.2.1, ValsB.pack_wf hf' hx.2.2.2.1 (fun _ _ => trivial), hx.2.2.2.2⟩
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨sg, hsg, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨g', hg', h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨p, hpk, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T', lo', hi', f'⟩, hY, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨big, hbig, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨y1, h1, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨y2, h2, h⟩ := h
    cases h
    obtain ⟨sA, rfl, hsA⟩ := Opt.maxConst lo hz hs
    obtain ⟨eA, rfl, heA⟩ := Opt.maxConst up hz he
    simp only [show ((0 : UInt64).toInt64).toInt = 0 by decide] at hsA heA
    have hse : ∀ i : Fin n.toNat, 0 ≤ (sA.get i).toInt ∧ (sA.get i).toInt ≤ (eA.get i).toInt ∧
        (eA.get i).toInt ≤ (m.toNat : Int) := fun i => by
      by_cases hp : P i
      · have := hx.2.2.1 i hp; rw [hsA i, heA i]; omega
      · rw [hsA i, heA i, ColB.get_unowned hx.1 hp, ColB.get_unowned hx.2.1 hp]; omega
    obtain ⟨hbW, hbk⟩ := Opt.bigOf lo hbig
    have hbw : ∀ j < n.toNat, (foRNuls n big)[j]? = some 0 → (raw .i64 n big)[j]? = some 0x7fffffffffffffff :=
      fun j hj h0 => (hbk j hj).2 ((hbk j hj).1.symm.trans h0)
    have hY' := Vals.cells_dense_wf (f := f) hb hse hw hex hY
      (ValsB.pack_wf hpk (Vals.gather_wf hg' hx.2.2.2.1) fun _ _ => trivial)
    have m1 := Opt.maskWith_get hbW hbw h1
    have m2 := Opt.maskWith_get hbW hbw h2
    refine ⟨Opt.ownedOn_flags hx.1 y1 fun j => ((m1 j).1).trans (hbk j.1 j.2).1,
      Opt.ownedOn_flags hx.1 y2 fun j => ((m2 j).1).trans (hbk j.1 j.2).1, fun j hj => ?_,
      hY'.2.2.2.1, scanOpt_valid h1, scanOpt_valid h2⟩
    have hb0 : (foRNuls n big)[j.1]? = some 0 := by
      rw [(hbk j.1 j.2).1]; exact ColB.flag_of_owned (o := true) lo hx.1 j hj
    have e3 : ColB.get (o := true) y1 j = ColB.get (o := false) lo' j := (m1 j).2 hb0
    have e4 : ColB.get (o := true) y2 j = ColB.get (o := false) hi' j := (m2 j).2 hb0
    rw [e3, e4]; exact hY'.2.2.1 j trivial
  | false, .arr B, n, ⟨m, lo, up, f⟩, y, h, P, hx, hall => by
    have hse := fun i => hx.2.2.1 i (hall rfl i)
    simp only [ValsB.pack] at h
    split at h; · cases h
    rename_i hb
    simp only [bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
    obtain ⟨_, -, h⟩ := Except.bind_eq_ok'.1 h
    split at h
    case isFalse =>
      rw [Except.bind_eq_ok'] at h; obtain ⟨f', hf', h⟩ := h
      cases h; exact ⟨hx.1, hx.2.1, hx.2.2.1, ValsB.pack_wf hf' hx.2.2.2.1 (fun _ _ => trivial), hx.2.2.2.2⟩
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨sg, hsg, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨g', hg', h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨p, hp, h⟩ := h
    have hm63 : m.toNat < 2 ^ 63 := by omega
    obtain ⟨SN, EN, hse', hb1, -⟩ := cellSpan_spec hse hm63 f
    refine (ValsB.WFOn_congr y fun i => ⟨fun _ => hall rfl i, fun _ => trivial⟩).1
      (Vals.cells_expand_wf hex h m.toNat (fun i hi => ?_) (by omega) (by omega)
        (ValsB.pack_wf hp (Vals.gather_wf hg' hx.2.2.2.1) fun _ _ => trivial))
    obtain ⟨e1, b1⟩ := cellSpan_width hse' hb1 hw i hi
    rw [e1, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; exact b1

  | o, .set B, _, x, y, h, _, hx, hall => by
    have ha : ValsB.pack (A := .arr B) k x = .ok y := by
      cases o <;> simpa only [ValsB.pack] using h
    have wx : ValsB.WFOn (A := .arr B) x _ := ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.2⟩
    have wy := ValsB.pack_wf (A := .arr B) ha wx hall
    obtain ⟨m, lo, hi, f⟩ := x
    obtain ⟨m', lo', hi', f'⟩ := y
    refine ⟨wy.1, wy.2.1, wy.2.2.1, wy.2.2.2.1, fun i hi => ?_, wy.2.2.2.2⟩
    have hr := ValsB.pack_row _ ha wx hall i hi
    simp only [ValsB.row] at hr
    rw [hr]
    exact hx.2.2.2.2.1 i hi
  | o, .nonEmpty B, _, x, y, h, _, hx, hall | o, .vec _ B, _, x, y, h, _, hx, hall
  | o, .bag B, _, x, y, h, _, hx, hall => by
    have ha : ValsB.pack (A := .arr B) k x = .ok y := by
      cases o <;> simpa only [ValsB.pack] using h
    have wx : ValsB.WFOn (A := .arr B) x _ := ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.2⟩
    have wy := ValsB.pack_wf (A := .arr B) ha wx hall
    obtain ⟨m, lo, hi, f⟩ := x
    obtain ⟨m', lo', hi', f'⟩ := y
    refine ⟨wy.1, wy.2.1, wy.2.2.1, wy.2.2.2.1, fun i hi => ?_, wy.2.2.2.2⟩
    have hr := ValsB.pack_row _ ha wx hall i hi
    simp only [ValsB.row] at hr
    rw [hr]
    exact hx.2.2.2.2.1 i hi
termination_by _ A => 2 * sizeOf A + (if A matches .set _ | .nonEmpty _ | .vec _ _ | .bag _ then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals (try split) <;> (try simp only [Bool.false_eq_true, ↓reduceIte, Obj.set.sizeOf_spec, Obj.nonEmpty.sizeOf_spec, Obj.vec.sizeOf_spec, Obj.bag.sizeOf_spec]) <;> omega

/-- **`Tab.pack` keeps `Tab.WF`** (`ValsB.pack_wf` on both sides). -/
theorem Tab.pack_wf {R t : Tab A B} (h : R.pack = .ok t) (hR : R.WF) : t.WF := by
  simp only [Tab.pack, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i x hx; split at h; · cases h
  rename_i y hy; cases h
  exact ⟨ValsB.pack_wf hx hR.1 fun _ _ => trivial, ValsB.pack_wf hy hR.2 fun _ _ => trivial⟩

namespace Tab

/-- **`R.pack` denotes `R`** (`ValsB.pack_row` on both sides): `foldRounds_holds`' `hpack`. -/
theorem pack_holds {k v : Obj} {R R' : Tab k v} (h : R.pack = .ok R') (wR : R.WF) (a : k.El) (b : v.El) :
    R'.Holds a b ↔ R.Holds a b := by
  unfold Tab.pack at h; simp only [bind, Except.bind_eq_ok'] at h
  obtain ⟨key, hk, val, hv, h⟩ := h
  cases h
  simp only [Tab.Holds, fun i => ValsB.pack_row _ hk wR.1 (fun _ _ => trivial) i trivial, fun i => ValsB.pack_row _ hv wR.2 (fun _ _ => trivial) i trivial]

end Tab

/-- **Groups are numbered in the order of their keys**: where a key's rows are runs (`kseen_runs`), rows `a < b` of two
different keys are in groups `groupOf a < groupOf b`. The first row `f` of `b`'s group, if it were before `a`'s,
would put `a` between two rows of one key. -/
theorem groupOf_lt_of_runs {K : Nat → List UInt64} {m : Nat}
    (runs : ∀ a b c, a ≤ b → b ≤ c → c < m → K a = K c → K b = K a) {a b : Nat} (hb : b < m) (hab : a < b)
    (hne : K a ≠ K b) : groupOf K m a < groupOf K m b := by
  have ha : a < m := by omega
  obtain ⟨fp, -, hg, -, -, hf⟩ := firsts_spec K m
  have hne' : groupOf K m a ≠ groupOf K m b := fun e => hne ((hg a ha b hb).1 e)
  obtain ⟨hja, hfa, hKa, -⟩ := hf a ha
  obtain ⟨hjb, hfb, hKb, -⟩ := hf b hb
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact h
  · exfalso
    have hl := List.pairwise_iff_getElem.1 fp _ _ hjb hja h
    have := runs (firstsOf K m)[groupOf K m b] a b (by omega) (by omega) hb hKb
    exact hne (this.trans hKb)


/-- **`kasc ≫ kseen ≫ kscatter .last` numbers every row by its key's rank**: row `r` gets `cd r < N`; two rows have one
number iff they have one `seenKey`, and a smaller number means `lexLe` and a different `seenKey`. -/
theorem codes_spec {A : Obj} {N : USize} {x : Vals A N} {es : List (AscKey × Enc)} (hes : ValsB.cols x = .ok es)
    {vs : List Enc} {p : Enc} (ha : kasc N es = .ok (vs, p)) {k : Nat} {g f : Enc}
    (hs : kseen N ((es.map (·.1)).zip vs) = .ok (k, g, f)) {code : Enc} (hsc : kscatter .last N p g N 0 = .ok code) :
    hasNul code = false ∧ ∃ cd : Nat → Nat, (∀ r < N.toNat, (Enc.raw .i64 N code)[r]?.getD 0 = (cd r).toUInt64 ∧ cd r < N.toNat) ∧
      (∀ a < N.toNat, ∀ b < N.toNat, cd a = cd b ↔ seenKey N es a = seenKey N es b) ∧
      ∀ a < N.toNat, ∀ b < N.toNat, cd a < cd b → lexLe (ascKeys N es) a b = true ∧ seenKey N es a ≠ seenKey N es b := by
  obtain ⟨ps, hp, hperm, -⟩ := asc_perm N es vs p ha
  have hps := asc_perm_grade ha hp hperm
  have hkey := Vals.sorted_key hes ha hp hperm
  have hlen : ps.length = N.toNat := by simpa using hperm.length_eq
  obtain ⟨-, hg, -⟩ := kseen_ok hs
  have hruns := kseen_runs hs
  generalize seenKey N ((es.map (·.1)).zip vs) = K at hg hkey hruns
  have hn := N.toNat_lt_size
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hc64 : ∀ a, a < N.toNat → a.toUInt64.toNat = a := fun a ha => by simp; omega
  have hrp : Enc.raw .i64 N p = (ps.map Nat.toUInt64).toArray := by
    rw [hp]; exact (wordsFoR_closed _ (by simp [hlen])).2.1
  have hrg : Enc.raw .i64 N g = Array.ofFn (n := N.toNat) fun i => (groupOf K N.toNat i.1).toUInt64 := by
    rw [hg]; exact (wordsFoR_closed _ (by simp)).2.1
  obtain ⟨-, -, -, hws, -, -, hlast⟩ := raw_scatter N p g N 0 code (by rw [hg]; exact hasNul_wordsFoR _) hsc
  have hnd : ps.Nodup := hperm.nodup_iff.2 (List.nodup_range)
  have hinj : ∀ i j (hi : i < ps.length) (hj : j < ps.length), ps[i] = ps[j] → i = j := fun i j hi hj e => by
    have hp := List.pairwise_iff_getElem.1 hnd
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd e (hp i j hi hj h)
    · exact h
    · exact absurd e.symm (hp j i hj hi h)
  have hlt : ∀ q (hq : q < ps.length), ps[q] < N.toNat := fun q hq =>
    List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem hq))
  have hrpk : ∀ k (hk : k < ps.length), (Enc.raw .i64 N p)[k]?.getD 0 = ps[k].toUInt64 := fun k hk => by
    rw [hrp]; simp [hk]
  have hrgk : ∀ q, q < N.toNat → (Enc.raw .i64 N g)[q]?.getD 0 = (groupOf K N.toNat q).toUInt64 := fun q hq => by
    rw [hrg]; simp [hq]
  have cq : ∀ q (hq : q < ps.length), (Enc.raw .i64 N code)[ps[q]]?.getD 0 = (groupOf K N.toNat q).toUInt64 := by
    intro q hq
    have := hlast q (by omega) fun k' h1 h2 e => by
      rw [hrpk k' (by omega), hrpk q hq] at e
      have e' := congrArg UInt64.toNat e
      rw [hc64 _ (hlt k' (by omega)), hc64 _ (hlt q hq)] at e'
      have := hinj _ _ (by omega) hq e'
      omega
    rw [hrpk q hq, hc64 _ (hlt q hq), hrgk q (by omega)] at this
    rw [this]; rfl
  have pos : ∀ r, ∃ q, r < N.toNat → ∃ hq : q < ps.length, ps[q] = r := fun r => by
    by_cases hr : r < N.toNat
    · obtain ⟨q, hq, e⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 hr))
      exact ⟨q, fun _ => ⟨hq, e⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  obtain ⟨pos, hpos⟩ := Classical.axiomOfChoice pos
  have hfl : (firstsOf K N.toNat).length ≤ N.toNat := by
    unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hKq : ∀ q (hq : q < ps.length), K q = seenKey N es ps[q] := hkey
  have hsort : ps.Pairwise fun i j => lexLe (ascKeys N es) i j = true ∧ (lexLe (ascKeys N es) j i = true → i < j) := by
    rw [hps]; exact (ascGrade_spec N.toNat (ascKeys N es)).2
  refine ⟨kscatter_plain hsc (by rw [hg]; exact hasNul_wordsFoR _), fun r => groupOf K N.toNat (pos r), fun r hr => ?_, fun a ha b hb => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨hq, e⟩ := hpos r hr
    refine ⟨?_, Nat.lt_of_lt_of_le (groupOf_lt (by omega)) hfl⟩
    rw [← cq _ hq, e]
  · obtain ⟨hqa, ea⟩ := hpos a ha
    obtain ⟨hqb, eb⟩ := hpos b hb
    show groupOf K N.toNat (pos a) = groupOf K N.toNat (pos b) ↔ _
    rw [(firsts_spec K N.toNat).2.2.1 _ (by omega) _ (by omega), hKq _ hqa, hKq _ hqb, ea, eb]
  · obtain ⟨hqa, ea⟩ := hpos a ha
    obtain ⟨hqb, eb⟩ := hpos b hb
    have hne : K (pos a) ≠ K (pos b) := fun e => by
      have := ((firsts_spec K N.toNat).2.2.1 _ (by omega) _ (by omega)).2 e
      simp only at hab; omega
    have hpab : pos a < pos b := by
      refine Classical.byContradiction fun hn => ?_
      rcases Nat.lt_or_ge (pos b) (pos a) with h | h
      · have := groupOf_lt_of_runs hruns (by omega) h (Ne.symm hne)
        simp only at hab; omega
      · have : pos a = pos b := by omega
        exact hne (by rw [this])
    refine ⟨?_, fun e => hne (by rw [hKq _ hqa, hKq _ hqb, ea, eb]; exact e)⟩
    have := (List.pairwise_iff_getElem.1 hsort _ _ hqa hqb hpab).1
    rwa [ea, eb] at this


theorem eval_eq_word {a b o : UInt64} (h : Op.eval .eq a b = .ok o) : o = if a = b then 1 else 0 := by
  have e : Op.eval .eq a b = .ok (if (a == b) = true then 1 else 0) := rfl
  rw [e, Except.ok.injEq] at h; rw [← h]; simp only [beq_iff_eq]


/-- **`cmpRows` is `<` and `=` of the rows**, row by row, as `0`/`1` words: `P.row i` against `T.row i` in `Obj.lt`
and in `=`. The group numbers are below `2 * m ≤ 2^63`, so the signed `lt` word reads them as naturals. -/
theorem Vals.cmpRows_spec {A : Obj} {m : USize} {P T : Vals A m} (hP : Vals.WF P) (hT : Vals.WF T)
    (hm : 2 * m.toNat ≤ 2 ^ 63) {c e : Enc} (h : Vals.cmpRows P T = .ok (c, e)) (i : Fin m.toNat) :
    ((Enc.raw .i64 m c)[i.1]?.getD 0 = 1 ↔ A.lt (P.row i) (T.row i)) ∧ (Enc.raw .i64 m c)[i.1]?.getD 0 ≤ 1 ∧
    ((Enc.raw .i64 m e)[i.1]?.getD 0 = 1 ↔ P.row i = T.row i) ∧ (Enc.raw .i64 m e)[i.1]?.getD 0 ≤ 1 ∧
    ((Enc.raw .i64 m c)[i.1]?.getD 0 = 0 → (Enc.raw .i64 m e)[i.1]?.getD 0 = 0 → A.lt (T.row i) (P.row i)) := by
  unfold Vals.cmpRows at h
  simp only [Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨n2, hn2, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨C, hC, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨es, hes, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨vs, p⟩, ha, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨k, g, f⟩, hs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨code, hsc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha', h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨sh, hsh, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨b, hb, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c', hc', h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨e', he', h⟩ := h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hn := catRows_ok hn2
  have hrow := fun c => ValsB.concat_row hn P T hC hP hT c (by split <;> trivial)
  obtain ⟨hnc, cd, hcd, heq, hlt⟩ := codes_spec hes ha hs hsc
  have hwC := Vals.concat_wf hn hC hP hT
  obtain ⟨cs, hcs, -⟩ := kasc_ok ha
  have hU := m.toNat_lt_size
  have hUs : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hc64 : ∀ x, x < 2 ^ 63 → x.toUInt64.toNat = x := fun x hx => by
    simpa using Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)
  have hoff : ∀ k < m.toNat, ((Enc.raw .i64 m sh)[k]?.getD 0).toNat = k + m.toNat := fun k hk => by
    rw [shiftCol_raw hsh k hk]; simp [UInt64.toNat_add]; omega
  have j := i.1
  have hj := i.2
  have hja : i.1 < n2.toNat := by omega
  have hjb : m.toNat + i.1 < n2.toNat := by omega
  have rA : (Enc.raw .i64 m a)[i.1]?.getD 0 = (cd i.1).toUInt64 := by
    obtain ⟨-, e1⟩ := kgather_word ha' hnc i.1 hj
    rw [e1, raw_pos_word hj, hc64 _ (by omega), (hcd i.1 hja).1]
  have rB : (Enc.raw .i64 m b)[i.1]?.getD 0 = (cd (m.toNat + i.1)).toUInt64 := by
    obtain ⟨-, e1⟩ := kgather_word hb hnc i.1 hj
    rw [e1, hoff _ hj, Nat.add_comm, (hcd _ hjb).1]
  have wA := (hcd i.1 hja).2
  have wB := (hcd _ hjb).2
  have rowA : ValsB.row C ⟨i.1, hja⟩ = P.row i := by rw [hrow]; simp [hj]
  have rowB : ValsB.row C ⟨m.toNat + i.1, hjb⟩ = T.row i := by
    rw [hrow, dif_neg (by simp)]; exact congrArg _ (Fin.ext (by simp))
  have lt1 : ∀ x y : Fin n2.toNat, cd x.1 < cd y.1 → A.lt (ValsB.row C x) (ValsB.row C y) := fun x y h => by
    obtain ⟨hl, hne⟩ := hlt x.1 x.2 y.1 y.2 h
    exact ValsB.lt_of_codes C _ hwC hes hcs x y trivial trivial (lexLe_lt _ hl hne)
  have eq1 : ∀ x y : Fin n2.toNat, cd x.1 = cd y.1 ↔ ValsB.row C x = ValsB.row C y := fun x y =>
    (heq x.1 x.2 y.1 y.2).trans ⟨fun k => ValsB.row_of_codes C _ hwC hes hcs x y trivial trivial k, fun r => ValsB.codes_of_row C _ hwC hes hcs x y trivial trivial r⟩
  have key : cd i.1 < cd (m.toNat + i.1) ↔ A.lt (P.row i) (T.row i) := by
    rw [← rowA, ← rowB]
    refine ⟨lt1 ⟨i.1, hja⟩ ⟨m.toNat + i.1, hjb⟩, fun hl => Classical.byContradiction fun hn => ?_⟩
    rcases Nat.lt_trichotomy (cd i.1) (cd (m.toNat + i.1)) with h | h | h
    · exact hn h
    · exact Obj.lt_irrefl A _ (by have := (eq1 ⟨i.1, hja⟩ ⟨m.toNat + i.1, hjb⟩).1 h; rw [this] at hl; exact hl)
    · exact Obj.lt_asymm A hl (lt1 ⟨m.toNat + i.1, hjb⟩ ⟨i.1, hja⟩ h)
  have key2 : cd i.1 = cd (m.toNat + i.1) ↔ P.row i = T.row i := by
    rw [← rowA, ← rowB]; exact eq1 ⟨i.1, hja⟩ ⟨m.toNat + i.1, hjb⟩
  obtain ⟨-, hv1⟩ := colMap_get hc'
  obtain ⟨v, hv, rv⟩ := hv1 i.1 hj
  obtain ⟨-, hw1⟩ := colMap_get he'
  obtain ⟨w, hw, rw'⟩ := hw1 i.1 hj
  rw [rA, rB, eval_lt_nat (by omega) (by omega)] at hv
  rw [rA, rB] at hw
  have hv' := Except.ok.inj hv
  have hw' := eval_eq_word hw
  simp only [if_neg (show ¬ QAtomicType.i64 = .u1 by decide)] at rv rw'
  rw [rv, Option.getD_some, ← hv']
  rw [rw', Option.getD_some, hw']
  have hi : (cd i.1).toUInt64 = (cd (m.toNat + i.1)).toUInt64 ↔ cd i.1 = cd (m.toNat + i.1) :=
    ⟨fun h => by have := congrArg UInt64.toNat h; rwa [hc64 _ (by omega), hc64 _ (by omega)] at this, fun h => by rw [h]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← key]; by_cases h : cd i.1 < cd (m.toNat + i.1) <;> simp [h]
  · by_cases h : cd i.1 < cd (m.toNat + i.1) <;> simp [h]
  · rw [← key2, ← hi]; by_cases h : (cd i.1).toUInt64 = (cd (m.toNat + i.1)).toUInt64 <;> simp [h]
  · by_cases h : (cd i.1).toUInt64 = (cd (m.toNat + i.1)).toUInt64 <;> simp [h]
  · intro hc he
    have h1 : ¬ cd i.1 < cd (m.toNat + i.1) := fun hh => by simp [hh] at hc
    have h2 : cd i.1 ≠ cd (m.toNat + i.1) := fun hh => by simp [hh] at he
    have := lt1 ⟨m.toNat + i.1, hjb⟩ ⟨i.1, hja⟩ (by simp only; omega)
    rwa [rowA, rowB] at this

/-- A bound read by `ColB.bound 0` at a row holding a value `≥ 0` is that value's word. -/
theorem ColB.bound_zero_word {o : Bool} {n : USize} {x : ColB o .i64 n} {y : Arr .i64 n} (hy : ColB.bound 0 x = .ok y)
    (j : Fin n.toNat) (hj : 0 ≤ (ColB.get x j).toInt) :
    (raw .i64 n y.enc)[j.1]?.getD 0 = (ColB.get x j).toInt.toNat.toUInt64 ∧ (ColB.get x j).toInt < 2 ^ 63 := by
  have e : (ColB.get (o := false) y j).toInt = (ColB.get x j).toInt := by
    rcases ColB.bound_get hy j with e | ⟨-, e⟩
    · rw [e, show ((0 : UInt64).toInt64).toInt = 0 by decide]; omega
    · exact congrArg Int64.toInt e
  rw [show ColB.get (o := false) y j = y.get j from rfl, Arr.get_i64 y j] at e
  obtain ⟨h63, hv⟩ := toInt64_nonneg (x := (raw .i64 n y.enc)[j.1]?.getD 0) (by rw [e]; exact hj)
  rw [← e, hv, Int.toNat_natCast]; exact ⟨UInt64.ofNat_toNat.symm, by omega⟩

/-- `x - 1` clamped at `0` by the signed `max`, the post chain of `cellsAscK`'s widths: `b - a - 1` of `a ≤ b < 2^63`. -/
theorem chain_pred_max {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 63) :
    chain [(.add, 0xffffffffffffffff), (.max, 0)] (b.toUInt64 - a.toUInt64) = .ok (b - a - 1).toUInt64 := by
  have e : (0xffffffffffffffff : UInt64) + (b.toUInt64 - a.toUInt64) = (b - a - 1).toUInt64 ∨ b = a := by
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact .inr rfl
    · left; apply UInt64.toNat_inj.1; simp [UInt64.toNat_add, UInt64.toNat_sub]; omega
  simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rcases e with e | rfl
  · rw [e]; split
    · rfl
    · rename_i hn
      simp only [Op.i, Int64.lt_iff_toInt_lt, toInt64_toInt_nat (show b - a - 1 < 2 ^ 63 by omega)] at hn
      have : (0 : UInt64).toInt64.toInt = 0 := by decide
      have : b - a - 1 = 0 := by omega
      rw [this]; rfl
  · simp only [Nat.sub_self, Nat.zero_sub, UInt64.sub_self]; decide

/-- **`cellsAscK` accepts ⇒ each owned cell is ascending**: on a row of `P` whose bounds lie in `[0, m]`, the cell's
rows are `Pairwise` `B.lt`. -/
theorem cellsAscK_ok {o : Bool} {B : Obj} {n m : USize} {strict : Bool} {lo hi : ColB o .i64 n} {f : Vals B m}
    {P : Arr .u1 n} (h : cellsAscK strict lo hi f P = .ok ()) (hf : Vals.WF f)
    (hb : ∀ i, P.get i = true → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (m.toNat : Int)) (i : Fin n.toNat) (hP : P.get i = true) :
    (sliceRows lo hi i (ValsB.row f)).Pairwise fun x y => B.lt x y ∨ (strict = false ∧ x = y) := by
  unfold cellsAscK at h
  simp only [Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨pairs, h, hnone⟩ := h
  unfold cellsAscPairs at h
  simp only [Bind.bind] at h
  by_cases hnm : 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat
  · rw [if_pos hnm] at h; cases h
  rw [if_neg hnm, Except.bind_eq_ok'] at h; obtain ⟨L, hL, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨H, hH, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨d, hd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h
  by_cases hT : 2 ^ 63 < 2 * T.toNat
  · simp only [if_pos hT] at h; cases h
  simp only [if_neg hT] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨s, hs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨i0, hi0, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨X, hX, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨i1, hi1, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Y, hY, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨c, e⟩, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨bad, hbad, h⟩ := h
  cases h
  have hm63 : m.toNat < 2 ^ 63 := by omega
  have hn63 : n.toNat < 2 ^ 63 := by omega
  have hnm' : n.toNat * m.toNat < 2 ^ 63 := by omega
  -- the widths: `hi - lo - 1` on `P`, `0` off it
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, ∀ g (hg : g < n.toNat), F g = if P.get ⟨g, hg⟩ then
      (ColB.get hi ⟨g, hg⟩).toInt.toNat - (ColB.get lo ⟨g, hg⟩).toInt.toNat - 1 else 0 :=
    ⟨fun g => if hg : g < n.toNat then (if P.get ⟨g, hg⟩ then
      (ColB.get hi ⟨g, hg⟩).toInt.toNat - (ColB.get lo ⟨g, hg⟩).toInt.toNat - 1 else 0) else 0,
     fun g hg => by simp only [dif_pos hg]⟩
  have hLw : ∀ g (hg : g < n.toNat), P.get ⟨g, hg⟩ = true →
      (raw .i64 n L.enc)[g]?.getD 0 = (ColB.get lo ⟨g, hg⟩).toInt.toNat.toUInt64 := fun g hg hp =>
    (ColB.bound_zero_word hL ⟨g, hg⟩ (hb _ hp).1).1
  have hww : ∀ g < n.toNat, (raw .i64 n w)[g]?.getD 0 = (wN g).toUInt64 := fun g hg => by
    have em := (colMap_raw hw).2.2.2 g hg
    obtain ⟨p, hp, ep⟩ := Arr.get_u1 P ⟨g, hg⟩
    rw [hp, Option.getD_some, ep] at em
    rw [hwN g hg]
    rcases Bool.eq_false_or_eq_true (P.get ⟨g, hg⟩) with hP' | hP'
    · have hbg := hb _ hP'
      have l := ColB.bound_zero_word hL ⟨g, hg⟩ hbg.1
      have r := ColB.bound_zero_word hH ⟨g, hg⟩ (by omega)
      obtain ⟨x, y, v, w', hx, hy, hv, hw', hdi⟩ := (colMap_chain hd).2.2.2 g hg
      simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq, l.1, r.1] at hx hy
      subst hx hy
      simp only [Op.eval, Except.ok.injEq] at hv; subst hv
      rw [chain_pred_max (by omega) (by omega)] at hw'; cases hw'
      simp only [if_neg (show ¬ QAtomicType.i64 = .u1 by decide)] at hdi
      rw [hdi, Option.getD_some] at em
      simp only [hP', if_true, Op.eval, Except.ok.injEq, UInt64.mul_one] at em ⊢
      exact em.symm
    · simp only [hP', Bool.false_eq_true, if_false, Op.eval, Except.ok.injEq, UInt64.mul_zero] at em ⊢
      exact em.symm
  have hwm : ∀ g < n.toNat, wN g ≤ m.toNat := fun g hg => by
    rw [hwN g hg]; split
    · have := hb _ (by assumption); omega
    · omega
  have hsn : ((List.range n.toNat).map wN).sum < 2 ^ 63 := by
    have := sum_range_le_mul (k := n.toNat) hwm; omega
  obtain ⟨hTn, hrun⟩ := expand_spec hex wN hww hsn hn63
  -- the row `i`: its cell is `[a, b)`
  have hbi := hb i hP
  obtain ⟨a, ha⟩ : ∃ a, a = (ColB.get lo i).toInt.toNat := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = (ColB.get hi i).toInt.toNat := ⟨_, rfl⟩
  have hab : a ≤ b ∧ b ≤ m.toNat := by omega
  have hwi : wN i.1 = b - a - 1 := by rw [hwN i.1 i.2]; simp only [hP, if_true, ha, hb']
  have hgS : ((List.range i.1).map wN).sum + wN i.1 ≤ ((List.range n.toNat).map wN).sum := by
    rw [← sum_range_succ']; exact sum_range_mono wN i.2
  have hwX : Vals.WF X := (ValsB.WFOn_congr X fun j => ⟨fun _ => trivial, fun _ =>
    let ⟨k, e, _⟩ := ValsB.gather_row f hX j; ⟨k, e, trivial⟩⟩).1 (ValsB.gather_wf hX _ hf)
  have hwY : Vals.WF Y := (ValsB.WFOn_congr Y fun j => ⟨fun _ => trivial, fun _ =>
    let ⟨k, e, _⟩ := ValsB.gather_row f hY j; ⟨k, e, trivial⟩⟩).1 (ValsB.gather_wf hY _ hf)
  -- each adjacent pair of the cell is `<`
  have hadj : ∀ k (hk : k + 1 < m.toNat), a ≤ k → k + 1 < b →
      B.lt (ValsB.row f ⟨k, by omega⟩) (ValsB.row f ⟨k + 1, hk⟩) ∨
        (strict = false ∧ ValsB.row f ⟨k, by omega⟩ = ValsB.row f ⟨k + 1, hk⟩) := fun k hk hak hkb => by
    have ht : ((List.range i.1).map wN).sum + (k - a) < T.toNat := by omega
    obtain ⟨hG, hu⟩ := hrun i.1 i.2 (((List.range i.1).map wN).sum + (k - a)) (by omega) (by omega)
    have hsw := (kgather_word hs L.plain _ ht).2
    rw [hG, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), hLw i.1 i.2 hP, ← ha] at hsw
    have hu' : (raw .i64 T u)[((List.range i.1).map wN).sum + (k - a)]?.getD 0 = (k - a).toUInt64 := by
      rw [hu]; congr 1; omega
    have e0 := (colMap_raw hi0).2.2.2 _ ht
    rw [hsw, hu'] at e0; simp only [Op.eval, Except.ok.injEq] at e0
    obtain ⟨x, y, v, w', hx, hy, hv, hw', hdi⟩ := (colMap_chain hi1).2.2.2 _ ht
    simp only [chain, List.foldlM_nil, List.foldlM_cons, pure, Except.pure, Except.ok.injEq, hsw, hu', bind,
      Except.bind] at hx hy hw'
    subst hx hy
    simp only [Op.eval, Except.ok.injEq] at hv hw'; subst hv hw'
    simp only [if_neg (show ¬ QAtomicType.i64 = .u1 by decide)] at hdi
    obtain ⟨j0, hj0, hrX⟩ := ValsB.gather_row f hX ⟨_, ht⟩
    obtain ⟨j1, hj1, hrY⟩ := ValsB.gather_row f hY ⟨_, ht⟩
    rw [← e0] at hj0
    rw [hdi, Option.getD_some] at hj1
    have hj0' : j0.1 = k := by rw [← hj0]; simp [UInt64.toNat_add]; omega
    have hj1' : j1.1 = k + 1 := by rw [← hj1]; simp [UInt64.toNat_add]; omega
    have hcmp := Vals.cmpRows_spec hwX hwY (by omega) hc ⟨_, ht⟩
    have hbt := Arr.noneK_get hnone ⟨_, ht⟩
    obtain ⟨q, hq, eq⟩ := Arr.get_u1 bad ⟨_, ht⟩
    obtain ⟨x, y, v, w', hx, hy, hv, hw', hdi⟩ :=
      (colMap_chain (colArr_ok hbad)).2.2.2 _ ht
    simp only [chain, List.foldlM_nil, List.foldlM_cons, pure, Except.pure, Except.ok.injEq, bind,
      Except.bind] at hx hy hw'
    subst hx hy
    simp only [Op.eval, Except.ok.injEq] at hw'; subst hw'
    rw [hq] at hdi; rw [hbt] at eq; subst eq
    simp only [if_true, Option.some.injEq] at hdi
    have hv0 : v ≠ 0 := by rintro rfl; simp [Op.w] at hdi
    simp only [Fin.val_mk] at hcmp
    obtain ⟨hlt, hc1, heq, he1, -⟩ := hcmp
    have key : (raw .i64 T c)[((List.range i.1).map wN).sum + (k - a)]?.getD 0 = 1 ∨
        (strict = false ∧ (raw .i64 T e)[((List.range i.1).map wN).sum + (k - a)]?.getD 0 = 1) := by
      have b01 : ∀ x : UInt64, x ≤ 1 → x = 0 ∨ x = 1 := fun x h => by
        have := UInt64.le_iff_toNat_le.1 h; simp only [UInt64.toNat_one] at this
        rcases (by omega : x.toNat = 0 ∨ x.toNat = 1) with e | e
        exacts [.inl (UInt64.toNat_inj.1 e), .inr (UInt64.toNat_inj.1 e)]
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, Op.eval, Except.ok.injEq] at hv <;> subst hv <;>
        rcases b01 _ hc1 with h0 | h0 <;> rcases b01 _ he1 with h1 | h1 <;> (try simp only [h0, h1] at hv0) <;>
        (try simp only [h0, h1]) <;> (try revert hv0) <;> decide
    have := Or.imp hlt.1 (fun h => And.intro h.1 (heq.1 h.2)) key
    rw [hrX, hrY] at this
    rwa [show ValsB.row f j0 = ValsB.row f ⟨k, by omega⟩ from congrArg _ (Fin.ext hj0'),
      show ValsB.row f j1 = ValsB.row f ⟨k + 1, hk⟩ from congrArg _ (Fin.ext hj1')] at this
  have htr : ∀ dd k (hk : k + dd + 1 < m.toNat), a ≤ k → k + dd + 1 < b →
      B.lt (ValsB.row f ⟨k, by omega⟩) (ValsB.row f ⟨k + dd + 1, hk⟩) ∨
        (strict = false ∧ ValsB.row f ⟨k, by omega⟩ = ValsB.row f ⟨k + dd + 1, hk⟩) := by
    intro dd; induction dd with
    | zero => intro k hk h1 h2; exact hadj k hk h1 h2
    | succ dd ih =>
      intro k hk h1 h2
      rcases ih k (by omega) h1 (by omega) with h | ⟨hs, e⟩ <;>
        rcases hadj (k + dd + 1) hk (by omega) h2 with h' | ⟨-, e'⟩
      · exact .inl (List.lt_trans h h')
      · exact .inl (lt_of_lt_of_eq h (congrArg B.key e'))
      · exact .inl (lt_of_eq_of_lt (congrArg B.key e) h')
      · exact .inr ⟨hs, e.trans e'⟩
  unfold sliceRows
  rw [List.pairwise_filterMap, List.pairwise_iff_getElem]
  intro p q hp hq hpq y hy y' hy'
  simp only [List.getElem_finRange, Fin.cast_mk] at hy hy'
  split at hy <;> split at hy' <;> simp only [Option.some.injEq, reduceCtorEq] at hy hy'
  subst hy hy'
  rename_i c1 c2
  simp only [List.length_finRange] at hp hq
  have := htr (q - p - 1) p (by omega) (by omega) (by omega)
  have e : (⟨p + (q - p - 1) + 1, by omega⟩ : Fin m.toNat) = ⟨q, hq⟩ := Fin.ext (show p + (q - p - 1) + 1 = q by omega)
  rwa [e] at this

/-- The naturals below `M` in `[L, H)`, for `0 ≤ L ≤ H`: `min H M - min L M` of them. -/
theorem countP_range_Ico (L H : Int) (h0 : 0 ≤ L) (h1 : L ≤ H) : ∀ M : Nat,
    (List.range M).countP (fun x : Nat => decide (L ≤ (x : Int) ∧ (x : Int) < H)) = (min H M - min L M).toNat
  | 0 => by simp; omega
  | M + 1 => by
    rw [List.range_succ, List.countP_append, countP_range_Ico L H h0 h1 M]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add, decide_eq_true_eq]
    split <;> omega

/-- A cell whose bounds lie in `[0, m]` holds `hi - lo` payload rows. -/
theorem sliceRows_length {α : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat)
    (r : Fin m.toNat → α) (hb : 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (m.toNat : Int)) :
    (sliceRows lo hi i r).length = ((ColB.get hi i).toInt - (ColB.get lo i).toInt).toNat := by
  have hm : (List.finRange m.toNat).map Fin.val = List.range m.toNat := by
    first | exact List.map_coe_finRange m.toNat | exact List.map_val_finRange m.toNat | simp
  have hc := List.countP_map (p := fun x : Nat => decide ((ColB.get lo i).toInt ≤ (x : Int) ∧
    (x : Int) < (ColB.get hi i).toInt)) (f := Fin.val) (l := List.finRange m.toNat)
  rw [hm, countP_range_Ico _ _ hb.1 hb.2.1] at hc
  simp only [sliceRows, List.length_filterMap_eq_countP]
  simp only [show ∀ j : Fin m.toNat, (if (ColB.get lo i).toInt ≤ (j.1 : Int) ∧ (j.1 : Int) < (ColB.get hi i).toInt then
      some (r j) else none).isSome = decide ((ColB.get lo i).toInt ≤ (j.1 : Int) ∧ (j.1 : Int) < (ColB.get hi i).toInt)
      from fun j => by split <;> simp_all]
  exact hc.symm.trans (by omega)

theorem sliceRows_map {α β : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat)
    (r : Fin m.toNat → α) (h : α → β) : (sliceRows lo hi i r).map h = sliceRows lo hi i (fun j => h (r j)) := by
  simp only [sliceRows, List.map_filterMap]
  congr; funext j; split <;> rfl

/-- Element `k` of a cell whose bounds lie in `[0, m]`: payload row `lo + k` while below `hi`. -/
theorem sliceRows_getElem? {α : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat)
    (r : Fin m.toNat → α) (hb : 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (m.toNat : Int)) (k : Nat) :
    (sliceRows lo hi i r)[k]? = if h : (ColB.get lo i).toInt.toNat + k < (ColB.get hi i).toInt.toNat then
      some (r ⟨(ColB.get lo i).toInt.toNat + k, by omega⟩) else none := by
  rw [sliceRows_eq, ColB.rowsImpl_eq, ColB.rowsImpl_eq]
  simp only [Array.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some, Array.toList_ofFn, List.getElem?_take,
    List.getElem?_drop, List.getElem?_ofFn]
  have := Int64.toNat_toInt (lo.get i); have := Int64.toNat_toInt (hi.get i)
  split <;> split <;> (try simp only [Fin.eta] at *) <;> first | omega | rfl | rw [dif_pos (by omega)] | rw [dif_neg (by omega)]

/-- **`cellsLenK` accepts ⇒ each owned cell holds `k` rows**: on a row of `P` whose bounds lie in `[0, m]`, its
`hi - lo` word is `k`'s (`k < 2^63`), so no wrap-around. -/
theorem cellsLenK_ok {o : Bool} {B : Obj} {n m : USize} {lo hi : ColB o .i64 n} {f : Vals B m} {P : Arr .u1 n}
    {k : Nat} (h : cellsLenK lo hi P k = .ok ())
    (hb : ∀ i, P.get i = true → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (m.toNat : Int)) (i : Fin n.toNat) (hP : P.get i = true) :
    (sliceRows lo hi i (ValsB.row f)).length = k := by
  unfold cellsLenK at h
  simp only [Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  unfold cellsLenBad at hc
  split at hc; · cases hc
  rename_i hk
  simp only [Bind.bind] at hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨H, hH, hc⟩ := hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨L, hL, hc⟩ := hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨W, hW, hc⟩ := hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨K, hK, hc⟩ := hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨e, he, hc⟩ := hc
  have hbi := hb i hP
  have l := ColB.bound_zero_word hL i hbi.1
  have r := ColB.bound_zero_word hH i (by omega)
  -- row `i` of `c` is `e < P` and `0`, with `P`'s `1`: `e`'s is `1`
  have hei : e.get i = true := by
    obtain ⟨v, w, hv, hw, hcw⟩ := colArr_u1_get hc (by decide) i
    rw [Arr.noneK_get h i] at hcw; rw [hP] at hv
    simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hw; subst hw
    revert hv hcw; cases e.get i <;> simp [Op.eval, Op.w] <;> (intro h; subst h; decide)
  obtain ⟨q, hq, eq⟩ := Arr.get_u1 e i
  obtain ⟨x, y, v, w, hx, hy, hv, hw, hdi⟩ := (colMap_chain (colArr_ok he)).2.2.2 i.1 i.2
  obtain ⟨x', y', v', w', hx', hy', hv', hw', hdi'⟩ := (colMap_chain hW).2.2.2 i.1 i.2
  simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq, l.1, r.1] at hx hy hw hx' hy' hw'
  subst hx hy hw hx' hy' hw'
  rw [hq] at hdi; rw [hei] at eq; subst eq
  rw [hdi', Option.getD_some, colConst_raw hK, Array.getElem?_replicate, if_pos i.2, Option.getD_some] at hv
  simp only [Op.eval, Op.w, Op.i, Except.ok.injEq] at hv hv'
  subst hv'
  have hs : (ColB.get hi i).toInt.toNat.toUInt64 - (ColB.get lo i).toInt.toNat.toUInt64 = k.toUInt64 := by
    rw [if_neg (show QAtomicType.i64 ≠ .u1 by decide)] at hv
    simp only [↓reduceIte, Option.some.injEq] at hdi
    rcases hX : ((ColB.get hi i).toInt.toNat.toUInt64 - (ColB.get lo i).toInt.toNat.toUInt64 == k.toUInt64) with _ | _
    · rw [hX] at hv; simp at hv; subst hv; simp at hdi
    · exact eq_of_beq hX
  have e1 := congrArg UInt64.toNat hs
  have t1 : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have t2 : (ColB.get hi i).toInt.toNat.toUInt64.toNat = (ColB.get hi i).toInt.toNat :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have t3 : (ColB.get lo i).toInt.toNat.toUInt64.toNat = (ColB.get lo i).toInt.toNat :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  simp only [UInt64.toNat_sub] at e1
  rw [sliceRows_length lo hi i _ hbi]
  omega

/-- **`cellsNonEmptyK` accepts ⇒ each owned cell is nonempty**: on a row of `P` whose bounds lie in `[0, m]`. -/
theorem cellsNonEmptyK_ok {o : Bool} {B : Obj} {n m : USize} {lo hi : ColB o .i64 n} {f : Vals B m} {P : Arr .u1 n}
    (h : cellsNonEmptyK lo hi P = .ok ())
    (hb : ∀ i, P.get i = true → 0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (m.toNat : Int)) (i : Fin n.toNat) (hP : P.get i = true) :
    sliceRows lo hi i (ValsB.row f) ≠ [] := by
  unfold cellsNonEmptyK at h
  simp only [Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  unfold cellsEmpty at hc
  simp only [Bind.bind] at hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨L, hL, hc⟩ := hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨H, hH, hc⟩ := hc
  rw [Except.bind_eq_ok'] at hc; obtain ⟨e, he, hc⟩ := hc
  have hbi := hb i hP
  have l := ColB.bound_zero_word hL i hbi.1
  have r := ColB.bound_zero_word hH i (by omega)
  have hei : e.get i = false := by
    obtain ⟨v, w, hv, hw, hcw⟩ := colArr_u1_get hc (by decide) i
    rw [Arr.noneK_get h i] at hcw; rw [hP] at hv
    simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hw; subst hw
    revert hv hcw; cases e.get i <;> simp [Op.eval, Op.w] <;> (intro h; subst h; decide)
  obtain ⟨q, hq, eq⟩ := Arr.get_u1 e i
  obtain ⟨x, y, v, w, hx, hy, hv, hw, hdi⟩ := (colMap_chain (colArr_ok he)).2.2.2 i.1 i.2
  simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq, l.1, r.1] at hx hy hw
  subst hx hy hw
  rw [hq] at hdi; rw [hei] at eq; subst eq
  simp only [if_true, Option.some.injEq, Bool.false_eq_true, if_false] at hdi
  simp only [Op.eval, Op.w, Op.i, Except.ok.injEq] at hv; subst hv
  have hlt : (ColB.get lo i).toInt < (ColB.get hi i).toInt := by
    -- v4.33's `split` does not reach the `if` under `hdi`'s `% 2`
    by_cases hn : (ColB.get hi i).toInt.toNat.toUInt64.toInt64 ≤ (ColB.get lo i).toInt.toNat.toUInt64.toInt64
    · simp only [hn] at hdi; exact absurd hdi (by decide)
    · rw [Int64.le_iff_toInt_le, toInt64_toInt_nat (x := (ColB.get hi i).toInt.toNat) (by omega),
        toInt64_toInt_nat (x := (ColB.get lo i).toInt.toNat) (by omega)] at hn
      omega
  unfold sliceRows
  rw [Ne, List.filterMap_eq_nil_iff]
  intro hall
  have := hall ⟨(ColB.get lo i).toInt.toNat, by omega⟩ (List.mem_finRange _)
  split at this
  · cases this
  · rename_i hc'; exact hc' ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- An owned row of `cellsBoundsOk`'s cell clause: its bounds lie in `[0, m]`. -/
theorem cellsBoundsOk_row {o : Bool} {n m : USize} {lo hi : ColB o .i64 n} {P : Fin n.toNat → Bool}
    (h : cellsBoundsOk m lo hi P = true) (i : Fin n.toNat) (hP : P i = true) :
    0 ≤ (ColB.get lo i).toInt ∧ (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧
      (ColB.get hi i).toInt ≤ (m.toNat : Int) := by
  simp only [cellsBoundsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  exact (h.2 i).resolve_left (by simp [hP])

/-- `cellsLayoutK` passes only where `cellsLayoutOk` holds. -/
theorem cellsLayoutK_ok {o : Bool} {n : USize} {lo hi : ColB o .i64 n} (h : cellsLayoutK lo hi = .ok ()) :
    cellsLayoutOk lo hi = true := by
  unfold cellsLayoutK at h
  by_contra hc
  simp [hc, throw, throwThe, MonadExceptOf.throw] at h

mutual
/-- **`ValsB.cellsOkOnK` passes only where `ValsB.cellsOkOn` holds** of `P`'s rows: each clause's `_ok`, a payload's
on the all-`1` mask (`tagCol_get`), the tree clauses on `P` read whole (`Arr.rowsImpl_eq`). -/
theorem ValsB.cellsOkOnK_ok : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) → {P : Arr .u1 n} →
    ValsB.cellsOkOnK x P = .ok () → ValsB.cellsOkOn x (fun i => P.get i) = true
  | _, .atom _, _, _, _, h => ColB.ownedOkK_ok h
  | _, .one, _, _, _, _ => rfl
  | _, .fix F, _, ⟨m, lo, hi, d, f⟩, P, h => by
    have hps : (fun i : Fin _ => (Arr.rowsImpl P)[i.1]?.getD false) = fun i => P.get i :=
      funext fun i => by simp [Arr.rowsImpl_eq]
    simp only [ValsB.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hv, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hb, h⟩ := h
    rw [hps] at h
    cases ht : cellTreeBad F lo hi f (fun i => P.get i) <;> simp only [ht] at h
    · cases hd : cellDepthBad F lo hi d f (fun i => P.get i) <;> simp only [hd] at h
      · rw [Except.bind_eq_ok'] at h; obtain ⟨t, htc, h⟩ := h
        have hf := Lang.PF.cellsOkOnK_ok f h
        rw [show (fun i => t.get i) = fun _ => true from funext (tagCol_get htc)] at hf
        simp only [ValsB.cellsOkOn, cellsBoundsOkK_ok hb, ht, hd, hf, cellsLayoutK_ok hv, Option.isNone_none, Bool.and_self]
      · cases h
    · cases h
  | _, .prod _ _, _, x, _, h => by
    simp only [ValsB.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, h₁, h₂⟩ := h
    simp only [ValsB.cellsOkOn, ValsB.cellsOkOnK_ok x.1 h₁, ValsB.cellsOkOnK_ok x.2 h₂, Bool.and_self]
  | _, .arr _, _, ⟨m, lo, hi, f⟩, _, h => by
    simp only [ValsB.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hv, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hb, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨t, htc, h⟩ := h
    have hf := ValsB.cellsOkOnK_ok f h
    rw [show (fun i => t.get i) = fun _ => true from funext (tagCol_get htc)] at hf
    simp only [ValsB.cellsOkOn, cellsBoundsOkK_ok hb, hf, cellsLayoutK_ok hv, Bool.and_self]
  | _, .set _, _, ⟨m, lo, hi, f⟩, P, h => by
    simp only [ValsB.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hv, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hb, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨t, htc, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hf, h⟩ := h
    have hf := ValsB.cellsOkOnK_ok f hf
    rw [show (fun i => t.get i) = fun _ => true from funext (tagCol_get htc)] at hf
    have hB := cellsBoundsOkK_ok hb
    simp only [ValsB.cellsOkOn, hB, hf, cellsLayoutK_ok hv, Bool.true_and, Bool.and_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    intro i
    cases hP : P.get i
    · rfl
    · simp [(cellsAscK_ok h (Vals.cellsOk_wf hf) (cellsBoundsOk_row hB) i hP).imp fun h =>
        h.resolve_right fun h => Bool.noConfusion h.1]
  | _, .bag _, _, ⟨m, lo, hi, f⟩, P, h => by
    simp only [ValsB.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hv, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hb, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨t, htc, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hf, h⟩ := h
    have hf := ValsB.cellsOkOnK_ok f hf
    rw [show (fun i => t.get i) = fun _ => true from funext (tagCol_get htc)] at hf
    have hB := cellsBoundsOkK_ok hb
    simp only [ValsB.cellsOkOn, hB, hf, cellsLayoutK_ok hv, Bool.true_and, Bool.and_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    intro i
    cases hP : P.get i
    · rfl
    · simp [(cellsAscK_ok h (Vals.cellsOk_wf hf) (cellsBoundsOk_row hB) i hP).imp fun h =>
        h.elim le_of_lt fun h => h.2 ▸ le_rfl]
  | _, .vec k _, _, ⟨m, lo, hi, f⟩, P, h => by
    simp only [ValsB.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hv, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hb, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨t, htc, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hf, h⟩ := h
    have hf := ValsB.cellsOkOnK_ok f hf
    rw [show (fun i => t.get i) = fun _ => true from funext (tagCol_get htc)] at hf
    have hB := cellsBoundsOkK_ok hb
    simp only [ValsB.cellsOkOn, hB, hf, cellsLayoutK_ok hv, Bool.true_and, Bool.and_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    intro i
    cases hP : P.get i
    · rfl
    · simp [cellsLenK_ok (f := f) h (cellsBoundsOk_row hB) i hP]
  | _, .nonEmpty _, _, ⟨m, lo, hi, f⟩, P, h => by
    simp only [ValsB.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hv, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hb, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨t, htc, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, hf, h⟩ := h
    have hf := ValsB.cellsOkOnK_ok f hf
    rw [show (fun i => t.get i) = fun _ => true from funext (tagCol_get htc)] at hf
    have hB := cellsBoundsOkK_ok hb
    simp only [ValsB.cellsOkOn, hB, hf, cellsLayoutK_ok hv, Bool.true_and, Bool.and_true, List.all_eq_true,
      List.mem_finRange, true_implies]
    intro i
    cases hP : P.get i
    · rfl
    · simp [cellsNonEmptyK_ok (f := f) h (cellsBoundsOk_row hB) i hP]
  | _, .sum _ _, _, s, _, h => by
    simp only [ValsB.cellsOkOnK] at h; simp only [ValsB.cellsOkOn]
    exact sumCellsOkK_ok (fun x _ h => ValsB.cellsOkOnK_ok x h) (fun y _ h => ValsB.cellsOkOnK_ok y h) _ h
/-- `Lang.PF.cellsOkOnK` passes only where `Lang.PF.cellsOkOn` holds: `ValsB.cellsOkOnK_ok` over the columns of `F`'s
shape rows. -/
theorem Lang.PF.cellsOkOnK_ok : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols o F n) →
    {P : Arr .u1 n} → Lang.PF.cellsOkOnK x P = .ok () → Lang.PF.cellsOkOn x (fun i => P.get i) = true
  | _, _, .one, _, _, _, _ => rfl
  | _, _, .X _, _, _, _, _ => rfl
  | _, _, .const _, _, x, _, h => ValsB.cellsOkOnK_ok x h
  | _, _, .prod _ _ _, _, x, _, h => by
    simp only [Lang.PF.cellsOkOnK, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨_, h₁, h₂⟩ := h
    simp only [Lang.PF.cellsOkOn, Lang.PF.cellsOkOnK_ok x.1 h₁, Lang.PF.cellsOkOnK_ok x.2 h₂, Bool.and_self]
  | _, _, .sum _ _ _, _, s, _, h => by
    simp only [Lang.PF.cellsOkOnK] at h; simp only [Lang.PF.cellsOkOn]
    exact sumCellsOkK_ok (fun x _ h => Lang.PF.cellsOkOnK_ok x h) (fun y _ h => Lang.PF.cellsOkOnK_ok y h) _ h
end

/-- **`ValsB.cellsOkK` passes only where `ValsB.cellsOk` holds**: `ValsB.cellsOkOnK_ok` on the all-`1` mask. -/
theorem ValsB.cellsOkK_ok {A : Obj} {n : USize} {x : Vals A n} (h : ValsB.cellsOkK x = .ok ()) :
    ValsB.cellsOk x = true := by
  simp only [ValsB.cellsOkK, Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨t, ht, h⟩ := h
  have := ValsB.cellsOkOnK_ok x h
  rwa [show (fun i => t.get i) = fun _ => true from funext (tagCol_get ht)] at this
end Rel
