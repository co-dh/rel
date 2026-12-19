module public import Rel.Kernel.Scatter public meta import Rel.Kernel.Scatter @[expose] public section

/-! Shared test helpers for the kernel `decide`-beside-`#guard` test files (`*Test.lean`). -/

namespace Rel.Kernel.TestKit
open Enc

/-- `k` as a `USize` whose `toNat` the kernel reduces: a literal's is `k % 2 ^ numBits`, and `numBits` is opaque. -/
def u (k : Nat) (h : k < 4294967296 := by decide) : USize := USize.ofNat32 k h

/-- `xs` as 8-byte elements. -/
def dense (xs : List UInt64) : ByteArray := xs.foldl (init := .empty) fun acc w => Column.pushBits acc w 8

/-- `xs` as a `foR` column, `Coc.encode` at 8 bytes. -/
def col (xs : List UInt64) : Enc := Coc.encode (u 8) (dense xs)

/-- `xs` with the rows `ns` null (`1+atom`, in band), as `wordsFoR` writes it; a null row's word is never read. -/
def ncol (xs : List UInt64) (ns : List Nat) : Enc :=
  wordsFoR xs.toArray (Column.packIds 1 xs.length fun i => (ns.contains i).toNat)

end Rel.Kernel.TestKit
