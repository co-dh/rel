module

public import Rel.Kernel.NoMin
 public import Rel.Kernel.Scatter public import Rel.KernelSpec.Encoding

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `knoMin` is sound: where the block metadata alone says so, `Enc.NoMin` holds. -/

namespace Rel.Kernel
open Column Verify

/-- A row of a `foR` column is `base + step * r`, `r` its residual: at most `ones w`, and not `0` at a row that is no null of
a flagged block (`foRNul`). -/
theorem foRBits_res (md pk : ByteArray) (st : Array Nat) (i : Nat) :
    ∃ r : UInt64, foRBits md pk st i = baseAt md (i / blk md) + stepAt md * r ∧
      r.toNat ≤ (ones (widthAt md (i / blk md))).toNat ∧
      (foRNul md pk st i = false → nulAt md (i / blk md) = true → r ≠ 0) := by
  refine ⟨_, rfl, resAt_le_ones _ _ _ _, fun hf hn h0 => ?_⟩
  simp only [foRNul, hn, Bool.true_and] at hf
  simp [h0] at hf

/-- Measured from `z`, the residual range stays positive and does not wrap. -/
theorem add_mul_ne {bs st r z : UInt64} {w d : Nat} (hw : w < 64) (hr : r.toNat ≤ (ones w).toNat) (hd : d ≤ r.toNat)
    (hlo : 1 ≤ (bs - z).toNat + st.toNat * d)
    (hhi : (bs - z).toNat + st.toNat * (2 ^ w - 1) < 2 ^ 64) :
    bs + st * r ≠ z := by
  intro h
  have h2 : (ones w).toNat = 2 ^ w - 1 := by
    rw [ones_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; have : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega); omega)
  rw [h2] at hr
  have h3 : st.toNat * d ≤ st.toNat * r.toNat := Nat.mul_le_mul_left _ hd
  have h4 : st.toNat * r.toNat ≤ st.toNat * (2 ^ w - 1) := Nat.mul_le_mul_left _ hr
  have hz : bs - z + st * r = 0 := by
    rw [UInt64.sub_eq_add_neg, UInt64.add_assoc, UInt64.add_comm (-z), ← UInt64.add_assoc, h, ← UInt64.sub_eq_add_neg, UInt64.sub_self]
  have he := congrArg UInt64.toNat hz
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_zero,
    Nat.mod_eq_of_lt (show st.toNat * r.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem knoMin_sound {t : QAtomicType} {n : USize} {e : Enc} (h : knoMin t n e = true) : Enc.NoMin t n e := by
  intro i hi hn hr
  cases e with
  | pos =>
    simp only [knoMin, decide_eq_true_eq] at h
    simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, hi, ite_true, Option.map_some, Option.some.injEq] at hr
    have := congrArg UInt64.toNat hr
    rw [UInt64.toNat_ofNat'] at this
    have := Nat.mod_le i (2 ^ 64); omega
  | foR md pk =>
    simp only [knoMin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨-, -⟩, hc, -⟩, hb⟩ := h
    simp only [foRNuls, Array.getElem?_map, Array.getElem?_range, hi, ite_true, Option.map_some, Option.some.injEq] at hn
    rw [raw_foR .i64 8 rfl (by decide) n md pk] at hr
    simp only [Array.getElem?_map, Array.getElem?_range, hi, ite_true, Option.map_some, Option.some.injEq] at hr
    have hf : foRNul md pk (blockStarts md) i = false := by
      by_cases hf : foRNul md pk (blockStarts md) i = true
      · simp [hf] at hn
      · simpa using hf
    have hbk : 0 < blk md := Nat.two_pow_pos _
    have hbb : i / blk md < (n.toNat + blk md - 1) / blk md := by
      rw [Nat.div_lt_iff_lt_mul hbk]
      have h1 := Nat.div_add_mod (n.toNat + blk md - 1) (blk md)
      have h2 := Nat.mod_lt (n.toNat + blk md - 1) hbk
      have h3 : (n.toNat + blk md - 1) / blk md * blk md = blk md * ((n.toNat + blk md - 1) / blk md) := Nat.mul_comm _ _
      omega
    have hbo := hb _ hbb
    simp only [blockMinOk, decide_eq_true_eq] at hbo
    obtain ⟨hw, hlo, hhi⟩ := hbo
    obtain ⟨r, hrb, hrl, hrn⟩ := foRBits_res md pk (blockStarts md) i
    have hX : foRBits md pk (blockStarts md) i = t.forbidden.toUInt64 := by
      have := UInt64.toNat_lt_size (foRBits md pk (blockStarts md) i)
      rw [Nat.mod_eq_of_lt (by simpa using this), UInt64.ofNat_toNat] at hr
      exact hr
    rw [hrb] at hX
    have hne := add_mul_ne (z := t.forbidden.toUInt64) (bs := baseAt md (i / blk md)) (st := stepAt md)
      (d := if nulAt md (i / blk md) then 1 else 0) hw hrl
    refine hne ?_ hlo hhi hX
    by_cases hnu : nulAt md (i / blk md) = true
    · rw [if_pos hnu]
      have := hrn hf hnu
      rw [Ne, ← UInt64.toNat_inj] at this
      exact Nat.pos_of_ne_zero this
    · rw [if_neg hnu]; exact Nat.zero_le _

end Rel.Kernel
