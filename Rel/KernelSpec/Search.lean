module

public import Rel.KernelSpec.Encoding
public import Rel.Kernel.Value
public import Rel.Kernel.Search
public import Rel.KernelSpec.Raw

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Verify.Search` the Rel kernels reach; `Rel.Verify.Search` imports it. -/


namespace Rel.Verify
open Rel Rel.Kernel

/-- `ordKey`'s mask at `w` bytes keeps the low `8 * w` bits. -/
theorem toNat_and_mask {w : Nat} (h1 : 1 ≤ w) (h8 : w ≤ 8) (v : UInt64) :
    (v &&& (if w == 8 then (0xffffffffffffffff : UInt64) else (2 ^ (8 * w) - 1).toUInt64)).toNat =
      v.toNat % 2 ^ (8 * w) := by
  -- the mask's 64 low bits by `decide`: `Nat.testBit_two_pow_sub_one` brings `Classical.choice`
  have hk : ∀ i, i < 64 → (2 ^ (8 * w) - 1).testBit i = decide (i < 8 * w) := by
    have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp : 2 ^ (8 * w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos := Nat.two_pow_pos (8 * w)
  have hm : (if w == 8 then (0xffffffffffffffff : UInt64) else (2 ^ (8 * w) - 1).toUInt64).toNat =
      2 ^ (8 * w) - 1 := by
    split
    · rename_i h; rw [beq_iff_eq.1 h]; rfl
    · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hand : v.toNat &&& (2 ^ (8 * w) - 1) = v.toNat % 2 ^ (8 * w) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < 64
    · rw [hk i hi, Bool.and_comm]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.false_and, Bool.and_false]
  rw [UInt64.toNat_and, hm, hand]

theorem ordKey_signed {w : Nat} (h1 : 1 ≤ w) (h8 : w ≤ 8) (v : UInt64) :
    ((ordKey w false true v).toNat : Int) = sx w v + ((2 ^ (8 * w - 1) : Nat) : Int) := by
  have hp : 2 ^ (8 * w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos := Nat.two_pow_pos (8 * w)
  have he : 2 ^ (8 * w) = 2 * 2 ^ (8 * w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have ht : (2 ^ (8 * w - 1) : Nat).toUInt64.toNat = 2 ^ (8 * w - 1) := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [ordKey, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_xor, toNat_and_mask h1 h8, ht]
  have hlt := Nat.mod_lt v.toNat hpos
  rw [xor_top (8 * w - 1) (v.toNat % 2 ^ (8 * w)) (by rw [show 8 * w - 1 + 1 = 8 * w by omega]; exact hlt)]
  unfold sx; split <;> omega






end Rel.Verify
