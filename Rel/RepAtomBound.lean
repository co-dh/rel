module

import all Init.Data.Array.Basic
import all Init.Data.Nat.Fold

public import Rel.Lang.DfnLaw
public import Rel.KernelSpec.Encoding
public import Rel.RepCanon

@[expose] public section

/-! **Bounds on the rows of an encoded `i64` column, read from its header.** A `foR` payload holds each element as its
block's base plus a residual of at most `ones (widthAt b)`, so every row lies in `[base, base + 2^w - 1]` of its
block. A generated
literal (`Gen.atom`) is dense words, so its bounds and its rows are read from its text (`Gen.atom_get`). -/

namespace Rel
open Kernel Lang

/-- A signed word plus an unsigned one, wrapping, is their sum when the sum is an `Int64`. -/
theorem add_toInt64 (b r : UInt64) (hl : -2 ^ 63 ≤ b.toInt64.toInt + r.toNat)
    (hh : b.toInt64.toInt + r.toNat < 2 ^ 63) : (b + r).toInt64.toInt = b.toInt64.toInt + r.toNat := by
  have h1 := UInt64.toNat_lt b
  have h2 := UInt64.toNat_lt r
  have h3 : (b + r).toNat = (b.toNat + r.toNat) % 2 ^ 64 := UInt64.toNat_add b r
  have e : ∀ c : UInt64, c.toInt64.toInt = if c.toNat < 2 ^ 63 then (c.toNat : Int) else (c.toNat : Int) - 2 ^ 64 :=
    fun c => by
    show BitVec.toInt c.toBitVec = _
    rw [BitVec.toInt_eq_toNat_cond]
    have h : c.toBitVec.toNat = c.toNat := rfl
    rw [h]; split <;> split <;> omega
  rw [e (b + r)]
  rw [e b] at hl hh ⊢
  split at hl <;> split at hh <;> split <;> omega

/-- A `foR` element is its block's base plus the column's step times a residual of at most `ones w`. -/
theorem foRBits_bound (md pk : ByteArray) (i : Nat) :
    ∃ r : UInt64, r.toNat ≤ (Column.ones (Column.widthAt md (i / Column.blk md))).toNat ∧
      Column.foRBits md pk #[] i = Column.baseAt md (i / Column.blk md) + Column.stepAt md * r := by
  refine ⟨Column.resAt pk (Column.blockStart md (i / Column.blk md)) (Column.widthAt md (i / Column.blk md))
    (i % Column.blk md), Verify.resAt_le_ones _ _ _ _, ?_⟩
  simp [Column.foRBits]

/-- A `foR` `i64` element is `foRBits` of its header and payload read as an `Int64`: the one reading the bound and the
equality of two literals' rows both go through. -/
theorem Arr.get_foR_eq {n : USize} (x : Arr .i64 n) {md pk : ByteArray} (hx : x.enc = .foR md pk) (i : Fin n.toNat) :
    x.get i = (Column.foRBits md pk #[] i.1).toInt64 := by
  rw [Arr.get_i64, hx]
  have hraw : (Enc.raw .i64 n (.foR md pk))[i.1]?.getD 0 = Column.foRBits md pk #[] i.1 := by
    simp [Enc.raw, QAtomicType.width, foRBits_starts]
  rw [hraw]

/-- **Every row of a `foR` `i64` column lies in `[lo, hi]`** when each block's base and base plus `step · ones w` (over
`Int`) do: the condition `hb` reads only the header (`baseAt`, `stepAt`, `widthAt`). -/
theorem Arr.get_foR_bound {n : USize} (x : Arr .i64 n) {md pk : ByteArray} (hx : x.enc = .foR md pk)
    (lo hi : Int) (hl : -2 ^ 63 ≤ lo) (hh : hi < 2 ^ 63)
    (hb : ∀ b < Column.nblk md, lo ≤ (Column.baseAt md b).toInt64.toInt ∧
      (Column.baseAt md b).toInt64.toInt +
        ((Column.stepAt md).toNat : Int) * (Column.ones (Column.widthAt md b)).toNat ≤ hi) (i : Fin n.toNat) :
    lo ≤ (x.get i).toInt ∧ (x.get i).toInt ≤ hi := by
  have hw := x.wf
  rw [hx] at hw
  have hlt : i.1 / Column.blk md < Column.nblk md := Nat.div_lt_of_lt_mul (by
    have := hw.2.2.1; have := i.2; have := Nat.mul_comm (Column.blk md) (Column.nblk md); omega)
  obtain ⟨r, hr, he⟩ := foRBits_bound md pk i.1
  obtain ⟨h1, h2⟩ := hb _ hlt
  rw [Arr.get_foR_eq x hx i, he]
  have hsr : ((Column.stepAt md).toNat : Int) * r.toNat ≤
      ((Column.stepAt md).toNat : Int) * (Column.ones (Column.widthAt md (i.1 / Column.blk md))).toNat :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 hr) (Int.natCast_nonneg _)
  have h0 : 0 ≤ ((Column.stepAt md).toNat : Int) * r.toNat :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  -- `hi - lo < 2^64`, so the product does not wrap
  have hm : (Column.stepAt md * r).toNat = (Column.stepAt md).toNat * r.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
    exact Int.ofNat_lt.1 (by rw [Int.natCast_mul]; omega)
  have := add_toInt64 (Column.baseAt md (i.1 / Column.blk md)) (Column.stepAt md * r)
    (by rw [hm, Int.natCast_mul]; omega) (by rw [hm, Int.natCast_mul]; omega)
  rw [this, hm, Int.natCast_mul]; omega

/-- **Every row of a generated `i64` literal lies in `[lo, hi]`** when every word of its text does (`Gen.atom_get`): the
hypothesis reads the text, so it is decided once the text is a literal. -/
theorem Lang.Gen.atom_get_bound {n : USize} {ws : List Nat} {hw : QAtomicType.i64.width.isSome = true}
    (hs : Gen.fits (64 * n.toNat) ws = true) (lo hi : Int)
    (hb : ∀ i < n.toNat, lo ≤ (Gen.word ws i).toInt64.toInt ∧ (Gen.word ws i).toInt64.toInt ≤ hi)
    (i : Fin n.toNat) :
    lo ≤ ((Gen.atom .i64 n ws hw).1.get i).toInt ∧ ((Gen.atom .i64 n ws hw).1.get i).toInt ≤ hi := by
  rw [(Gen.atom_get (hw := hw) ⟨hs, nofun⟩ (by decide) i).1]
  exact hb i i.2

/-- **Every row of one generated literal is a row of another** when every word `i` of the second text is some word `j`
of the first: both searches are over `Nat` positions below the texts' word counts, so it is decided once the texts are
literals, with no case split on `i` (a `subst` inside a program's auto-param reverts its whole context). -/
theorem Lang.Gen.atom_row_mem {n n0 : USize} {ws ws0 : List Nat} {hw : QAtomicType.i64.width.isSome = true}
    {hw0 : QAtomicType.i64.width.isSome = true}
    (hs : Gen.fits (64 * n.toNat) ws = true) (hs0 : Gen.fits (64 * n0.toNat) ws0 = true)
    (h : ∀ i < n0.toNat, ∃ j, j < n.toNat ∧ Gen.word ws j = Gen.word ws0 i) (i : Fin n0.toNat) :
    ∃ j : Fin n.toNat, (Gen.atom .i64 n ws hw).1.get j = (Gen.atom .i64 n0 ws0 hw0).1.get i := by
  obtain ⟨j, hj, h⟩ := h i i.2
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [(Gen.atom_get (hw := hw) ⟨hs, nofun⟩ (by decide) _).1, (Gen.atom_get (hw := hw0) ⟨hs0, nofun⟩ (by decide) _).1]
  exact congrArg _ h

end Rel
