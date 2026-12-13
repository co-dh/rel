module

public import Rel.Kernel.Scatter

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `knoMin`: whether `Enc.NoMin` holds of a column, answered from the block metadata alone (no residual is read).
A block's rows are `base + step * r` with `r` at most `2 ^ width - 1` (and at least 1 where the block is flagged, a flagged
block's residual 0 being the null), so if that whole range avoids the forbidden word no non-null row holds it.
The test is sufficient, not exact (it does not read which residuals occur), so `false` means "unknown": the caller runs the
exact pass (`Opt.ofEnc`). -/

namespace Rel.Kernel
open Column

/-- A flagged block reserves residual zero. All other residuals must stay strictly
inside the word range ranked from the forbidden word, without wrapping. -/
def blockMinOk (z : UInt64) (md : ByteArray) (b : Nat) : Bool :=
  let r := (baseAt md b - z).toNat
  let s := (stepAt md).toNat
  decide (widthAt md b < 64 ∧ 1 ≤ r + s * (if nulAt md b then 1 else 0) ∧
    r + s * (2 ^ widthAt md b - 1) < 2 ^ 64)

/-- **The no-min test of a column from its metadata** (`Enc.NoMin`, `knoMin_sound`): the blocks of the `n` rows each pass
`blockMinOk`, the metadata being the layout `Enc.WF` asks of it (`lgOk`, `stepOk`, the blocks cover `n`, the step field
inside it). `false` is "unknown", never "a row holds the forbidden word". A `pos` column holds `0 .. n-1`, which reaches the forbidden word only past its index. -/
@[extern "qlean_k_nomin"]
def knoMin (t : QAtomicType) (n : USize) (e : @& Enc) : Bool :=
  match e with
  | .foR md _ => lgOk md && stepOk md && decide (n.toNat ≤ blk md * nblk md ∧ 33 * nblk md + 32 ≤ md.size) &&
      (List.range ((n.toNat + blk md - 1) / blk md)).all (blockMinOk t.forbidden.toUInt64 md)
  | .pos => decide (n.toNat ≤ t.forbidden.toUInt64.toNat)

end Rel.Kernel
