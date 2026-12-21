
import Rel.Kernel.CocTestBase import Rel.Kernel.TestKit import Rel.Kernel.Need @[expose] public section

/-! `Coc.encode`'s `u1` columns read back by `Column.foROpt` and `Column.u1Ok`. -/

namespace Rel.Kernel.CocTest
open Enc TestKit

/-- A `u1` column `xs` (bytes, `0` or `1`) with nulls at `ns`: its width at block 0, `Column.u1Ok`, and its rows read back. -/
def readU (xs : List UInt8) (ns : List Nat) : Nat × Bool × List (Option UInt64) :=
  let r := mp (Coc.encode (u 1) ⟨xs.toArray⟩ (Column.packIds 1 xs.length fun i => (ns.contains i).toNat))
  (Column.widthAt r.1 0, Column.u1Ok r.1 r.2, (List.range xs.length).map (Column.foROpt r.1 r.2 #[]))

/-- The same `u1` column as `readU` held as 8-byte words, the form the CSV reader writes (`wordsFoR`). -/
def readW (xs : List UInt64) (ns : List Nat) : Nat × Bool × List (Option UInt64) :=
  let r := mp (Coc.encode (u 8) (dense xs) (Column.packIds 1 xs.length fun i => (ns.contains i).toNat))
  (Column.widthAt r.1 0, Column.u1Ok r.1 r.2, (List.range xs.length).map (Column.foROpt r.1 r.2 #[]))

-- `0 1 null 0`: base -1, residuals 1 2 0 1, width 2; `u1Ok` reads the rows of such a block and holds
example : readU [0, 1, 0, 0] [2] = (2, true, [some 0, some 1, none, some 0]) := by decide +kernel
#guard readU [0, 1, 0, 0] [2] == (2, true, [some 0, some 1, none, some 0])

-- the same as 8-byte words; a `2` among them is residual 3, which `u1Ok` refuses
example : readW [0, 1, 0, 0] [2] = (2, true, [some 0, some 1, none, some 0]) := by decide +kernel
#guard readW [0, 1, 0, 0] [2] == (2, true, [some 0, some 1, none, some 0])
#guard readW [0, 2, 0] [2] == (2, false, [some 0, some 2, none])

end Rel.Kernel.CocTest
