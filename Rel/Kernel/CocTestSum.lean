
import Rel.Kernel.CocTestBase import Rel.Kernel.TestKit import Rel.Kernel.Need @[expose] public section

/-! `Coc.encode`'s block sum against the language's `sum` over `foROpt`. -/

namespace Rel.Kernel.CocTest
open Enc TestKit

/-- Block `b`'s sum as the language states it, `sum ≜ inr° ≫ ⦇0,+⦈` over `foROpt`: the values added, a null skipped
(wrapping at 64 bits, as the kernel's `bsum` does). -/
def blockSum (metadata pack : ByteArray) (starts : Array Nat) (b : Nat) : UInt64 :=
  (List.range (Column.blk metadata)).foldl (init := 0) fun acc j =>
    match Column.foROpt metadata pack starts (b * Column.blk metadata + j) with | none => acc | some v => acc + v

-- `sum 100 0N 105 = 205` (null-zero: folds skip null): the language's sum over `foROpt` (`blockSum`) and the
-- writer's `bsum` of the flagged block (`Coc.nulBlock`), base 99 and residuals 1 and 6, so `99 * 2 + 7`
def sumN (xs : List UInt64) (ns : List Nat) : UInt64 × UInt64 :=
  let nul := Column.packIds 1 xs.length fun i => (ns.contains i).toNat
  let r := mp (Coc.encode (u 8) (dense xs) nul)
  (blockSum r.1 r.2 (Column.blockStarts r.1) 0, (Coc.nulBlock (2 ^ Column.lgEnc) 1 8 xs.length 0 (dense xs) nul).2.2.1)
example : sumN [100, 0, 105] [1] = (205, 205) := by decide +kernel
#guard sumN [100, 0, 105] [1] == (205, 205)

end Rel.Kernel.CocTest
