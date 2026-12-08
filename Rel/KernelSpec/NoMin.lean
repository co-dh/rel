module

public import Rel.Kernel.NoMin
public import Rel.KernelSpec.Closure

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

/-- **The word `base + step * r` is not `2^63`** where its integer value stays inside the open `Int64` range: `bs` the base
read signed, `r` at least `d` and at most `2^w - 1`. -/
theorem add_mul_ne {bs st r : UInt64} {w d : Nat} (hw : w < 64) (hr : r.toNat ≤ (ones w).toNat) (hd : d ≤ r.toNat)
    (hlo : -2 ^ 63 < (if bs.toNat < 2 ^ 63 then (bs.toNat : Int) else bs.toNat - 2 ^ 64) + ((st.toNat * d : Nat) : Int))
    (hhi : (if bs.toNat < 2 ^ 63 then (bs.toNat : Int) else bs.toNat - 2 ^ 64) + ((st.toNat * (2 ^ w - 1) : Nat) : Int) < 2 ^ 63) :
    bs + st * r ≠ 0x8000000000000000 := by
  intro h
  have h1 := congrArg UInt64.toNat h
  have h2 : (ones w).toNat = 2 ^ w - 1 := by
    rw [ones_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; have : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega); omega)
  rw [h2] at hr
  have h3 : st.toNat * d ≤ st.toNat * r.toNat := Nat.mul_le_mul_left _ hd
  have h4 : st.toNat * r.toNat ≤ st.toNat * (2 ^ w - 1) := Nat.mul_le_mul_left _ hr
  rw [UInt64.toNat_add, UInt64.toNat_mul] at h1
  simp only [show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl] at h1
  have := bs.toNat_lt
  generalize st.toNat * r.toNat = P at *
  generalize st.toNat * d = D at *
  generalize st.toNat * (2 ^ w - 1) = M at *
  split at hlo <;> split at hhi <;> omega

theorem knoMin_sound {n : USize} {e : Enc} (h : knoMin n e = true) : Enc.NoMin n e := by
  intro i hi hn hr
  cases e with
  | pos =>
    simp only [knoMin, decide_eq_true_eq] at h
    simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, hi, ite_true, Option.map_some, Option.some.injEq] at hr
    have := congrArg UInt64.toNat hr
    rw [UInt64.toNat_ofNat'] at this
    simp at this; omega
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
    have hX : foRBits md pk (blockStarts md) i = 0x8000000000000000 := by
      have := UInt64.toNat_lt_size (foRBits md pk (blockStarts md) i)
      rw [Nat.mod_eq_of_lt (by simpa using this), UInt64.ofNat_toNat] at hr
      exact hr
    rw [hrb] at hX
    by_cases hnu : nulAt md (i / blk md) = true
    · simp only [hnu, ite_true] at hlo
      exact add_mul_ne hw hrl (d := 1) (by have := hrn hf hnu; rw [Ne, ← UInt64.toNat_inj] at this; exact Nat.pos_of_ne_zero this) (by simpa using hlo) hhi hX
    · simp only [hnu, ite_false] at hlo
      exact add_mul_ne hw hrl (d := 0) (Nat.zero_le _) (by simpa using hlo) hhi hX
end Rel.Kernel
