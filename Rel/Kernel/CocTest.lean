import Rel.Kernel.Scatter
import Rel.Kernel.Search

/-! `Coc.encode`'s `decide`-beside-`#guard` pairs on the exact bytes: each `example` evaluates the Lean body, each
`#guard` the Rust export, against one literal. The blocks include a high and a low outlier, which the width spans;
then patched and framed columns, given as bytes because only a nullable block writes a patch, through the Rust
readers `qlean_coc_decode`, `qlean_coc_over` and `qlean_k_scatter`. -/

namespace Rel.Kernel.CocTest
open Enc

/-- `k` as a `USize` whose `toNat` the kernel reduces: a literal's is `k % 2 ^ numBits`, and `numBits` is opaque. -/
def u (k : Nat) (h : k < 4294967296 := by decide) : USize := USize.ofNat32 k h

/-- `xs` as 8-byte elements. -/
def dense (xs : List UInt64) : ByteArray := xs.foldl (init := .empty) fun acc w => Column.pushBits acc w 8

/-- A `foR` column's two fields, metadata and pack; empty for `pos`, which no `Coc.encode` answers. -/
def mp : Enc → ByteArray × ByteArray
  | .foR m p => (m, p)
  | _ => (.empty, .empty)

/-- `xs` encoded at 8 bytes, as the metadata and pack bytes. -/
def enc (xs : List UInt64) : List UInt8 × List UInt8 :=
  let r := mp (Coc.encode (u 8) (dense xs))
  (r.1.data.toList, r.2.data.toList)

/-- `v` as `k` little-endian bytes. -/
def le (v : UInt64) (k : Nat := 8) : List UInt8 := (List.range k).map fun i => (v >>> (8 * i).toUInt64).toUInt8

/-- One block's metadata: base, maximum, offset 0, sum, the trailer (null, count, `lg` 10), the width. -/
def md (mn mx s n : UInt64) (w : UInt8) : List UInt8 :=
  le mn ++ le mx ++ le 0 ++ le s ++ le 0x8000000000000000 ++ le n ++ le 10 ++ [w]

/-- A one-block patch list of 8-byte elements: its count, its flag word, the elements, `exc_off`, `exc_pos` (each
section padded to 8 bytes) and `last`. -/
def patches (word : UInt64) (raw : List UInt64) (pos : List Nat) (last : List UInt8) : List UInt8 :=
  le raw.length.toUInt64 ++ le word ++ raw.flatMap (le ·) ++ le 0 ++ le raw.length.toUInt64
    ++ pos.flatMap (fun p => le p.toUInt64 2) ++ List.replicate ((8 - 2 * pos.length % 8) % 8) 0 ++ last

-- residuals 4 0 5 0: width 3
example : enc [11, 7, 12, 7] = (md 7 12 37 4 3, [68, 1] ++ List.replicate 382 0) := by decide +kernel
#guard enc [11, 7, 12, 7] == (md 7 12 37 4 3, [68, 1] ++ List.replicate 382 0)

-- residuals 0 1: width 1
example : enc [0, 1] = (md 0 1 1 2 1, [2] ++ List.replicate 127 0) := by decide +kernel
#guard enc [0, 1] == (md 0 1 1 2 1, [2] ++ List.replicate 127 0)

-- Each instance below is the fewest elements its case needs: `decide +kernel`'s memory grows with the elements read and
-- the pack's `2 ^ lgEnc * width / 8` bytes (17 at width 4 took 13.7 GB through `kscatter`).
-- one outlier 2 ^ 32 after two zeros: width 33 from the minimum, no patch
def outlier : List UInt64 := [0, 0, 4294967296]
def outlierBytes : List UInt8 × List UInt8 :=
  (md 0 4294967296 4294967296 3 33, List.replicate 12 0 ++ [4] ++ List.replicate 4211 0)
example : enc outlier = outlierBytes := by decide +kernel
#guard enc outlier == outlierBytes

-- a low outlier 0 under 2 ^ 32 and 2 ^ 32 + 1: the frame stays at the minimum, width 33
def lifted : List UInt64 := [0, 4294967296, 4294967297]
def liftedBytes : List UInt8 × List UInt8 :=
  (md 0 4294967297 8589934593 3 33, List.replicate 8 0 ++ [6, 0, 0, 0, 4] ++ List.replicate 4211 0)
example : enc lifted = liftedBytes := by decide +kernel
#guard enc lifted == liftedBytes

/-- A `foR` column from its metadata and pack bytes. -/
def ofBytes (r : List UInt8 × List UInt8) : Enc := .foR ⟨r.1.toArray⟩ ⟨r.2.toArray⟩

/-- `outlier` at width 0 with 2 ^ 32 patched. -/
def patched : Enc := ofBytes (md 0 4294967296 4294967296 3 0, patches 8 [4294967296] [2] [])

/-- `lifted` at width 1 with the frame section holding 2 ^ 32 and 0 patched. -/
def framed : Enc :=
  ofBytes (md 0 4294967297 8589934593 3 1, [4] ++ List.replicate 127 0 ++ patches (8 ||| 256) [0] [0] (le 4294967296))

/-- The `n` elements of `e` decoded by `Coc.decode`. -/
def decoded (e : Enc) (n : USize) : List UInt8 := (Coc.decode (u 8) e n).data.toList

example : decoded patched (u 3) = (dense outlier).data.toList := by decide +kernel
#guard decoded patched (u 3) == (dense outlier).data.toList
example : decoded framed (u 3) = (dense lifted).data.toList := by decide +kernel
#guard decoded framed (u 3) == (dense lifted).data.toList

/-- The `n` elements of `e` summed by `Coc.over`. -/
def summed (e : Enc) (n : USize) : Int64 := Coc.over .add Int64.minValue (mp e).1 (mp e).2 n

example : summed patched (u 3) = 4294967296 := by decide +kernel
#guard summed patched (u 3) == 4294967296
example : summed framed (u 3) = 8589934593 := by decide +kernel
#guard summed framed (u 3) == 8589934593

/-- `xs` at 8 bytes with the rows `ns` null, encoded by `Coc.encode`, as the metadata and pack bytes. -/
def encN (xs : List UInt64) (ns : List Nat) : List UInt8 × List UInt8 :=
  let r := mp (Coc.encode (u 8) (dense xs) (Column.packIds 1 xs.length fun i => (ns.contains i).toNat))
  (r.1.data.toList, r.2.data.toList)

/-- Each row of `encN xs ns` read back by `Column.foROpt`: `none` at a null, tested on the block. `enc` is the writer,
`Coc.encode` unless a `decide` passes `Coc.encodeAt` at a smaller block (see the `Int64.min` pair below). -/
def readN (xs : List UInt64) (ns : List Nat)
    (enc : ByteArray → ByteArray → ByteArray × ByteArray := fun x n => mp (Coc.encode (u 8) x n)) : List (Option UInt64) :=
  let r := enc (dense xs) (Column.packIds 1 xs.length fun i => (ns.contains i).toNat)
  (List.range xs.length).map (Column.foROpt r.1 r.2 #[])

-- values 3 4 6 at rows 0 2 3, nulls at 1 4: base 2 (least value less one), range 4 so width 3, flagged (131);
-- residuals 1 0 2 4 0
example : encN [3, 0, 4, 6, 0] [1, 4] = (md 2 6 13 5 131, [129, 8] ++ List.replicate 382 0) := by decide +kernel
#guard encN [3, 0, 4, 6, 0] [1, 4] == (md 2 6 13 5 131, [129, 8] ++ List.replicate 382 0)
example : readN [3, 0, 4, 6, 0] [1, 4] = [some 3, none, some 4, some 6, none] := by decide +kernel
#guard readN [3, 0, 4, 6, 0] [1, 4] == [some 3, none, some 4, some 6, none]

-- `Int64.min` in a block holding a null reads as null: it is no value of the block, residual 0
example : readN [0x8000000000000000, 0x7fffffffffffffff, 0] [2] = [none, some 0x7fffffffffffffff, none] := by
  decide +kernel
#guard readN [0x8000000000000000, 0x7fffffffffffffff, 0] [2] == [none, some 0x7fffffffffffffff, none]
example : readN [0x8000000000000000, 5, 0] [2] = [none, some 5, none] := by decide +kernel
#guard readN [0x8000000000000000, 5, 0] [2] == [none, some 5, none]

-- the same at width 64 (values `-2 ^ 62` and `2 ^ 62`), where the least key's distance from the base fits the width.
-- The Lean body runs at the least block the layout admits, `2 ^ 6`: the kernel walks the pack from byte 0 on every byte
-- a reader takes, 8192 bytes a block at `lgEnc` and 512 at 6; the answer is the same rows.
example : readN [0x8000000000000000, 0xc000000000000000, 0x4000000000000000, 0] [3]
    (fun x n => Coc.encodeAt 6 (u 8) x true n) = [none, some 0xc000000000000000, some 0x4000000000000000, none] := by
  decide +kernel
#guard readN [0x8000000000000000, 0xc000000000000000, 0x4000000000000000, 0] [3] ==
    [none, some 0xc000000000000000, some 0x4000000000000000, none]

-- every row null: width 0, flagged (128), no residual bytes
example : encN [0, 0] [0, 1] = (md 0 0 0 2 128, []) := by decide +kernel
#guard encN [0, 0] [0, 1] == (md 0 0 0 2 128, [])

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

-- no null: the unpatched column, here the same bytes as `encode`'s
example : encN [11, 7, 12, 7] [] = enc [11, 7, 12, 7] := by decide +kernel
#guard encN [11, 7, 12, 7] [] == enc [11, 7, 12, 7]

/-- `xs` as a `foR` column. -/
def col (xs : List UInt64) : Enc := Coc.encode (u 8) (dense xs)

/-- A `kscatter` answer as its metadata and pack bytes. -/
def view : Except String Enc → String ⊕ (List UInt8 × List UInt8)
  | .error s => .inl s
  | .ok (.foR md p) => .inr (md.data.toList, p.data.toList)
  | .ok _ => .inl "not foR"

-- the patched and the framed column as `kscatter`'s `e`, each row to its own cell: the answer is the writer's column
example : view (kscatter .last (u 3) (col ((List.range 3).map (·.toUInt64))) patched (u 3) 0) = .inr outlierBytes := by
  decide +kernel
#guard view (kscatter .last (u 3) (col ((List.range 3).map (·.toUInt64))) patched (u 3) 0) == .inr outlierBytes
example : view (kscatter .last (u 3) (col ((List.range 3).map (·.toUInt64))) framed (u 3) 0) = .inr liftedBytes := by
  decide +kernel
#guard view (kscatter .last (u 3) (col ((List.range 3).map (·.toUInt64))) framed (u 3) 0) == .inr liftedBytes

/-! Element width 1 through `qlean_coc_encode` and `qlean_coc_decode`: the first block above at one byte an element. -/

/-- `xs` as 1-byte elements. -/
def bytes1 (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

example : (fun r : ByteArray × ByteArray => (r.1.data.toList, r.2.data.toList)) (mp (Coc.encode (u 1) (bytes1 [11, 7, 12, 7])))
    = (md 7 12 37 4 3, [68, 1] ++ List.replicate 382 0) := by decide +kernel
#guard (fun r : ByteArray × ByteArray => (r.1.data.toList, r.2.data.toList)) (mp (Coc.encode (u 1) (bytes1 [11, 7, 12, 7])))
    == (md 7 12 37 4 3, [68, 1] ++ List.replicate 382 0)
example : (Coc.decode (u 1) (Coc.encode (u 1) (bytes1 [11, 7, 12, 7])) (u 4)).data.toList = [11, 7, 12, 7] := by
  decide +kernel
#guard (Coc.decode (u 1) (Coc.encode (u 1) (bytes1 [11, 7, 12, 7])) (u 4)).data.toList == [11, 7, 12, 7]

-- a `pos` column decodes to its positions: 3 elements of 2 bytes, `0 1 2` little-endian
example : (Coc.decode (u 2) .pos (u 3)).data.toList = [0, 0, 1, 0, 2, 0] := by decide +kernel
#guard (Coc.decode (u 2) .pos (u 3)).data.toList == [0, 0, 1, 0, 2, 0]

/-! The boolean writer: `Coc.boolsOf` answers `Coc.bools`' `u1` column. -/

/-- A writer's answer as the metadata and pack bytes. -/
def parts (r : ByteArray × ByteArray) : List UInt8 × List UInt8 := (r.1.data.toList, r.2.data.toList)

/-- One mixed block's pack: the bitmap byte, then the rest of the block's 128 residual bytes. -/
def mixed (b : UInt8) : List UInt8 := b :: List.replicate 127 0

-- the `u1` layout on literal bytes: a mixed block width 1 with its bitmap as the residuals, an all-1 and an all-0
-- block width 0 at base 1 and 0
example : parts (Coc.bools 5 (Column.bitAt (bytes1 [21]))) = (md 0 1 3 5 1, mixed 21) := by decide +kernel
#guard parts (Coc.boolsOf (u 5) (bytes1 [21])) == (md 0 1 3 5 1, mixed 21)
example : parts (Coc.bools 5 (Column.bitAt (bytes1 [0b11111]))) = (md 1 1 5 5 0, []) := by decide +kernel
#guard parts (Coc.boolsOf (u 5) (bytes1 [0b11111])) == (md 1 1 5 5 0, [])
example : parts (Coc.bools 5 (Column.bitAt (bytes1 [0]))) = (md 0 0 0 5 0, []) := by decide +kernel
#guard parts (Coc.boolsOf (u 5) (bytes1 [0])) == (md 0 0 0 5 0, [])

-- `boolsOf` against `bools` of the bitmap's bits: a mixed, an all-0 and a short all-1 block, and a bitmap shorter than
-- `n`. Both are Lean (`boolsOf` has no extern; the Rust writer of this layout is `encode` at width 1, pinned below)
#guard parts (Coc.boolsOf (u 2600) (packOf 2600 fun i => (i % 3 == 0 && i < 1024) || 2048 ≤ i)) ==
  parts (Coc.bools 2600 (Column.bitAt (packOf 2600 fun i => (i % 3 == 0 && i < 1024) || 2048 ≤ i)))
#guard parts (Coc.boolsOf (u 12) (bytes1 [0b101])) == parts (Coc.bools 12 (Column.bitAt (bytes1 [0b101])))

-- a sparse `u1` column through `Coc.encode` at width 1: one `1` in 64 rows is the bitmap at width 1 (128 bytes),
-- `bools`' layout
def sparse : ByteArray := ⟨(Array.range 64).map fun i => if i == 5 then 1 else 0⟩
example : parts (mp (Coc.encode (u 1) sparse)) = (md 0 1 1 64 1, mixed 32) := by decide +kernel
#guard parts (mp (Coc.encode (u 1) sparse)) == (md 0 1 1 64 1, mixed 32)
#guard parts (mp (Coc.encode (u 1) sparse)) == parts (Coc.bools 64 fun i => i == 5)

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
  (blockSum r.1 r.2 (Column.blockStarts r.1) 0, (Coc.nulBlock (2 ^ Column.lgEnc)8 xs.length 0 (dense xs) nul).2.2.1)
example : sumN [100, 0, 105] [1] = (205, 205) := by decide +kernel
#guard sumN [100, 0, 105] [1] == (205, 205)

/-- `Kernel.stop` returns its model where the model is all there is; the C export exits, so no `#guard`. -/
example : Kernel.stop (α := Nat) (fun _ => "m") (fun _ => 7) = 7 := rfl

end Rel.Kernel.CocTest
