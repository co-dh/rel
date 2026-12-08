module

public import Rel.Kernel.Scatter

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `knoMin`: whether `Enc.NoMin` holds of a column, answered from the block metadata alone (no residual is read).
A block's rows are `base + step * r` with `r` at most `2 ^ width - 1` (and at least 1 where the block is flagged, a flagged
block's residual 0 being the null), so if that whole range stays strictly inside the `Int64` range no row is the word 2^63.
The test is sufficient, not exact (it does not read which residuals occur), so `false` means "unknown": the caller runs the
exact pass (`Opt.ofEnc`). -/

namespace Rel.Kernel
open Column

/-- Block `b`'s rows, as integers `base + step * r` over `r` in its residual range, all lie strictly between `-2^63` and
`2^63`: no row of the block is the word `2^63`. A width of 64 is never decided (`false`). -/
def blockMinOk (md : ByteArray) (b : Nat) : Bool :=
  let bs : Int := if (baseAt md b).toNat < 2 ^ 63 then ((baseAt md b).toNat : Int) else (baseAt md b).toNat - 2 ^ 64
  decide (widthAt md b < 64 ∧ -2 ^ 63 < bs + (if nulAt md b then ((stepAt md).toNat : Int) else 0) ∧
    bs + ((stepAt md).toNat * (2 ^ widthAt md b - 1) : Nat) < 2 ^ 63)

/-- **The no-min test of a column from its metadata** (`Enc.NoMin`, `knoMin_sound`): the blocks of the `n` rows each pass
`blockMinOk`, the metadata being the layout `Enc.WF` asks of it (`lgOk`, `stepOk`, the blocks cover `n`, the step field
inside it). `false` is "unknown", never "a row holds 2^63". A `pos` column holds `0 .. n-1`, which reaches `2^63` only
past `n = 2^63`. -/
@[extern "qlean_k_nomin"]
def knoMin (n : USize) (e : @& Enc) : Bool :=
  match e with
  | .foR md _ => lgOk md && stepOk md && decide (n.toNat ≤ blk md * nblk md ∧ 33 * nblk md + 32 ≤ md.size) &&
      (List.range ((n.toNat + blk md - 1) / blk md)).all (blockMinOk md)
  | .pos => decide (n.toNat ≤ 2 ^ 63)

end Rel.Kernel
