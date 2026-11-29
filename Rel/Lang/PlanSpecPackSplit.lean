module

public import Rel.Lang.PlanSpecExpand
public import Rel.RepPack

@[expose] public section

/-! # `ValsB.pack` of an array column, split into the plan's branches (E9c-v)

`ValsB.pack k ⟨m, lo, hi, f⟩ = .ok Y` plus the bounds' well-formedness is exactly one of the two branches
`packLeafB_builds` takes: keep (`pack k f`, bounds kept) or cut (every kernel answer of `hcut`, the packed payload and
`Y`'s new bounds). -/

open Rel Rel.Kernel Rel.Verify

namespace Rel.Lang.Plan

theorem cellsBound_facts (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {n m : USize}
    (hb : ¬ 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat) :
    n < 2 ^ 63 ∧ m < 2 ^ 63 ∧ ¬ 2 ^ 63 / (m + 1) < n + 1 := by
  have hn : n.toNat < 2 ^ 63 := by have := Nat.zero_le (n.toNat * m.toNat); omega
  have hm : m.toNat < 2 ^ 63 := by have := Nat.zero_le (n.toNat * m.toNat); omega
  have hsz : 2 ^ 63 < USize.size := h63 ▸ USize.toNat_lt_size (2 ^ 63)
  have e1 : (m + 1).toNat = m.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  have e2 : (n + 1).toNat = n.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  refine ⟨USize.lt_iff_toNat_lt.2 (by rw [h63]; exact hn), USize.lt_iff_toNat_lt.2 (by rw [h63]; exact hm), ?_⟩
  rw [USize.lt_iff_toNat_lt, USize.toNat_div, e1, e2, h63]
  intro h
  have := (Nat.div_lt_iff_lt_mul (by omega)).1 h
  have e : (n.toNat + 1) * (m.toNat + 1) = n.toNat * m.toNat + n.toNat + m.toNat + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

/-- the widths facts of a `pack` cut, shared -/
theorem pack_widths
    {B : Obj} {n m : USize} {lo hi : Arr .i64 n} {f : Vals B m} {w P : Enc}
    (hb : ¬2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat)
    (hse : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧
      (hi.get i).toInt ≤ (m.toNat : Int))
    (hw : colMap .sub n hi.enc lo.enc = .ok w) (hP : colPrefix .add n w = .ok P) :
    hasNul w = false ∧ (0 < n.toNat → ((P.raw .i64 n)[n.toNat - 1]?.getD 0).toNat < 2 ^ 63) ∧
      ∃ S, S < 2 ^ 63 ∧ (n.toNat = 0 → S = 0) ∧ ∀ _ : 0 < n.toNat, (P.raw .i64 n)[n.toNat - 1]?.getD 0 = S.toUInt64 := by
  have hm63 : m.toNat < 2 ^ 63 := by omega
  obtain ⟨SN, EN, hse', hb1, -⟩ := cellSpan_spec hse hm63 f
  have hwid := cellSpan_width hse' hb1 hw
  have hwn : hasNul w = false := (colMap_closed (kscanStream_ne (by decide) _ _ _) hw (Or.inl rfl)).2.2
  have hs := sum_range_le_mul (k := n.toNat) (wN := fun i => EN i - SN i) (c := m.toNat) fun i hi => (hwid i hi).2
  have hS : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63 := by
    have : n.toNat * m.toNat ≤ n.toNat * m.toNat + n.toNat + m.toNat := by omega
    omega
  have hl := colPrefix_add_sum hP (fun i => EN i - SN i) fun G hG => (hwid G hG).1
  have hlast : ∀ _ : 0 < n.toNat, (P.raw .i64 n)[n.toNat - 1]?.getD 0 =
      (((List.range n.toNat).map fun i => EN i - SN i).sum).toUInt64 := fun h0 => by
    have := hl (n.toNat - 1) (by omega)
    rwa [show n.toNat - 1 + 1 = n.toNat by omega] at this
  refine ⟨hwn, fun h0 => ?_, _, hS, fun h0 => by simp [h0], hlast⟩
  rw [hlast h0, toNat_toUInt64 (by omega)]; exact hS

/-- **The model cut test is the plan's**: `0 < m ∧ k · S ≤ m` against `m ≠ 0 ∧ ¬ (k ≠ 0 ∧ m / k < T)`, `T` the word of
`S` (`k = 0` makes both true at `m ≠ 0`). -/
theorem cut_iff {k S : Nat} (hk : k.toUSize.toNat = k) {m T : USize}
    (hT : T.toNat = S) :
    (0 < m.toNat ∧ k * S ≤ m.toNat) ↔ (m ≠ 0 ∧ ¬ (k ≠ 0 ∧ m / k.toUSize < T)) := by
  have e0 : m ≠ 0 ↔ 0 < m.toNat := by
    rw [Nat.pos_iff_ne_zero]; exact not_congr ⟨fun h => by simp [h], fun h => USize.toNat_inj.mp (by simpa using h)⟩
  rw [e0, USize.lt_iff_toNat_lt, USize.toNat_div, hk, hT]
  refine and_congr_right fun _ => ?_
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [not_and, Nat.not_lt, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0), Nat.mul_comm]
    exact ⟨fun h _ => h, fun h => h h0⟩

/-- **`ValsB.pack` of one array column at `o = false`, split into the plan's branches**: the kernel answers of the
widths (`w`) and their prefix sum (`r0`, count `Tv`), then either the keep branch (`pack k f`, bounds kept) or the cut
branch with every kernel answer `packLeafB_builds` asks (`hcut`), the packed cut payload `p` and `Y`'s new bounds. -/
theorem pack_arr_split_false (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {k : Nat} (hk : k.toUSize.toNat = k)
    {B : Obj} {n m : USize} {lo hi : Arr .i64 n} {f : Vals B m} {Y : Vals (.arr B) n}
    (hse : ∀ i : Fin n.toNat, 0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧
      (hi.get i).toInt ≤ (m.toNat : Int))
    (h : ValsB.pack k (⟨m, lo, hi, f⟩ : Vals (.arr B) n) = .ok Y) :
    ∃ (w z0 : Enc) (r0 : Enc × Option UInt64) (f4 : Option UInt64) (Tv : USize),
      kscan .sub false .i64 .i64 n none [(n, hi.enc), (n, lo.enc)] [] [] = .ok (w, f4) ∧ colConst n 0 = .ok z0 ∧
      kscan .add false .i64 .i64 n (some z0) [(n, z0), (n, w)] [] [] = .ok r0 ∧ (n ≠ 0 → r0.2.isSome) ∧
      Tv = (if n = 0 then 0 else (r0.2.getD 0).toUSize + 0) ∧
      (((m = 0 ∨ (k ≠ 0 ∧ m / k.toUSize < Tv)) ∧ ∃ f', ValsB.pack k f = .ok f' ∧ Y = ⟨m, lo, hi, f'⟩) ∨
       (m ≠ 0 ∧ ¬ (k ≠ 0 ∧ m / k.toUSize < Tv) ∧ ∃ (oc scx z1 G0 g1 uc gs ac hic0 : Enc) (r1 : Enc × Option UInt64)
          (f7 f8 f9 f6 : Option UInt64) (y : ValsB false B Tv) (p : ValsB false B Tv) (lo' hi' : Arr .i64 n),
        kscan .sub false .i64 .i64 n none [(n, r0.1), (n, w)] [] [] = .ok (oc, f7) ∧
        kscatter .max n oc .pos (Tv + 1) 0 = .ok scx ∧ colConst (Tv + 1) 0 = .ok z1 ∧
        kscan .max false .i64 .i64 (Tv + 1) (some z1) [(Tv + 1, z1), (Tv + 1, scx)] [] [] = .ok r1 ∧
        (Tv + 1 ≠ 0 → r1.2.isSome) ∧ kgather Tv .pos (Tv + 1) r1.1 = .ok G0 ∧ kgather Tv G0 n oc = .ok g1 ∧
        kscan .sub false .i64 .i64 Tv none [(Tv, .pos), (Tv, g1)] [] [] = .ok (uc, f8) ∧
        kgather Tv G0 n lo.enc = .ok gs ∧
        kscan .add false .i64 .i64 Tv none [(Tv, gs), (Tv, uc)] [] [] = .ok (ac, f9) ∧
        ValsB.gather Tv ac f = .ok y ∧ kscan .first false .i64 .i64 n none [(n, r0.1)] [] [] = .ok (hic0, f6) ∧
        ValsB.pack k y = .ok p ∧ Y = ⟨Tv, lo', hi', p⟩ ∧ lo'.enc = oc ∧ hi'.enc = hic0)) := by
  simp only [ValsB.pack] at h
  split at h; · cases h
  rename_i hb
  simp only [Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨_, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨w, hw, h⟩ := h
  split at h; · cases h
  rename_i P hP
  obtain ⟨hwn, hlt, S, hS, hS0, hlast⟩ := pack_widths (f := f) hb hse hw hP
  obtain ⟨z0, r0, hz0, hk0, hr0e⟩ := colPrefix_kscan hP
  obtain ⟨f4, hwb⟩ := colMap_kscan hw
  have hr0 : n ≠ 0 → r0.2.isSome := kscan_last_isSome (w := 8) rfl (kscanStream_ne (by decide) _ _ _)
    (colPrefix_hF hz0 (Or.inr hwn)) hk0
  have hf : ∃ md pk, P = .foR md pk := hr0e ▸ kscan_foR hk0
  have hlc := lastCount_eq (colPrefix_closed hP (hF := Or.inr hwn)).2.1 (colPrefix_closed hP (hF := Or.inr hwn)).2.2
    hf (x := S) hS hlast hS0
  have hT := lastCount_kscan hP hwn hlt hz0 hk0
  rw [hlc] at hT
  have hsz : 2 ^ 63 < USize.size := h63 ▸ USize.toNat_lt_size (2 ^ 63)
  have hTn : (if n = 0 then (0 : USize) else (r0.2.getD 0).toUSize + 0).toNat = S := by
    rw [← hT]; exact Nat.mod_eq_of_lt (by omega : S < USize.size)
  have hci := cut_iff hk hTn (m := m)
  refine ⟨w, z0, r0, f4, _, hwb, hz0, hk0, hr0, rfl, ?_⟩
  split at h
  case isFalse hc =>
    rw [hlc] at hc
    rw [Except.bind_eq_ok'] at h; obtain ⟨f', hf', h⟩ := h
    cases h
    refine Or.inl ⟨?_, f', hf', rfl⟩
    have := mt hci.2 hc
    by_cases hm : m = 0
    · exact Or.inl hm
    · exact Or.inr (Classical.byContradiction fun hn => this ⟨hm, hn⟩)
  case isTrue hc =>
    rw [hlc] at hc
    obtain ⟨hm, hn⟩ := hci.1 hc
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨T, G, u⟩, hex, h⟩ := h; try dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨sg, hsg, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨g', hg', h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨p, hp, h⟩ := h
    obtain ⟨z0', oc, scx, z1, g1, r0', r1, f0, f2, hz0', hk0', hr0', hT', ho, hsc, hz1, hk1, hr1, hG, hg1, hu⟩ :=
      expand_kernels hwn (fun P' hP' => by rw [hP] at hP'; cases hP'; exact hlt) hex
    obtain rfl : z0 = z0' := Except.ok.inj (hz0.symm.trans hz0')
    obtain rfl : r0 = r0' := Except.ok.inj (hk0.symm.trans hk0')
    subst hT'
    obtain ⟨P2, lo', hi', f7, f6, rfl, hP2, hlo', hhi'⟩ := cells_kernels h
    obtain rfl : P = P2 := Except.ok.inj (hP.symm.trans hP2)
    obtain ⟨f9, hix'⟩ := colMap_kscan hix
    refine Or.inr ⟨hm, hn, oc, scx, z1, G, g1, u, sg, ix, hi'.enc, r1, f0, f2, f9, f6, g', p, lo', hi', ho, hsc, hz1,
      hk1, hr1, hG, hg1, hu, hsg, hix', hg', (by rw [hr0e]; exact hhi'), hp, rfl, ?_, rfl⟩
    rw [hr0e] at ho; exact (Prod.mk.inj (Except.ok.inj (hlo'.symm.trans ho))).1

end Rel.Lang.Plan

