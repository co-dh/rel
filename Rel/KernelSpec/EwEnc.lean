module

public import Rel.KernelSpec.Encoding
public import Rel.KernelSpec.Elementwise
public import Rel.Kernel.Coc
public import Rel.KernelSpec.Distinct
public import Rel.Kernel.Structural
public import Rel.Kernel.Value
public import Rel.Kernel.Elementwise

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Verify.EwEnc` the Rel kernels reach; `Rel.Verify.EwEnc` imports it. -/


namespace Rel.Verify

open Rel Rel.Kernel

theorem toUSize_toNat_of_le8 (w : Nat) (hw : w ≤ 8) : w.toUSize.toNat = w := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Nat.toUSize, h] <;> omega

/-- **The Frame-of-Reference round trip on a payload**: decoding what `Coc.encode` wrote gives the
    elements back, at the widths it packs (`1 < w`: `byte` and `char` stay dense). -/
theorem elemsW_decode_encode (w : Nat) (hw1 : 1 < w) (hw : w ≤ 8) (x : ByteArray) (n : USize)
    (hn : n.toNat = x.size / w) {m p : ByteArray} (h : Coc.encode w.toUSize x = .foR m p) :
    elemsW w (Coc.decode w.toUSize (.foR m p) n) = elemsW w x := by
  simp only [Coc.encode, Enc.foR.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Coc.decode, Coc.elems, toUSize_toNat_of_le8 w hw, List.foldl_map]
  rw [elemsW_foldl_mod _ w (by omega) hw, hn]
  apply List.ext_getElem (by simp [elemsW])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [elemsW, List.getElem_map, List.getElem_range]
  apply UInt64.toNat_inj.1
  have hlt : ∀ v : UInt64, v.toNat % 2 ^ (8 * w) < 2 ^ 64 := fun _ =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hlt _), foRBits_encode_bits Rel.Column.lgEnc (by decide) 1 w hw1 hw x i h1
    (fun _ _ _ => Int.one_dvd _)]

theorem eq_of_ite_some {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then some x else none) = some y) : x = y := by
  split at h
  · exact Option.some.inj h
  · cases h

theorem eq_of_ite_none {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then none else some x) = some y) : x = y := by
  split at h
  · cases h
  · exact Option.some.inj h



end Rel.Verify








