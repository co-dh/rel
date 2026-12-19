module

public import Rel.Kernel.Seen
public import Rel.Kernel.TestKit
public meta import Rel.Kernel.TestKit
public meta import Rel.Kernel.Op

@[expose] public section

/-! `kscatter`'s `decide`-beside-`#guard` pairs: each `example` evaluates the Lean body, each `#guard` the Rust export
`qlean_k_scatter`, against one literal. -/

namespace Rel.Kernel.ScatterTest
open Enc TestKit

/-- An answer as its error, or its metadata and pack bytes. -/
def view : Except String Enc → String ⊕ (List UInt8 × List UInt8)
  | .error s => .inl s
  | .ok (.foR md p) => .inr (md.data.toList, p.data.toList)
  | .ok _ => .inl "not foR"

-- row 2 overwrites row 0's cell; cells 1 and 3 keep the fill: the bytes the Lean model `Coc.encodeAt` writes for
-- `[11, 7, 12, 7]`, not the extern `Coc.encode`, so the `#guard` holds the Rust against Lean
def wrote : String ⊕ (List UInt8 × List UInt8) :=
  let r := Coc.encodeAt Column.lgEnc 1 (u 8) ([11, 7, 12, 7].foldl (init := .empty) fun acc w => Column.pushBits acc w 8)
  .inr (r.1.data.toList, r.2.data.toList)
example : view (kscatter .last (u 3) (col [2, 0, 2]) (col [10, 11, 12]) (u 4) 7) = wrote := by decide +kernel
#guard view (kscatter .last (u 3) (col [2, 0, 2]) (col [10, 11, 12]) (u 4) 7) == wrote

-- an index `≥ n` is the error, named with its row, never dropped
def past : String ⊕ (List UInt8 × List UInt8) := .inl "scatter: index 5 at row 1 is not below n = 3"
example : view (kscatter .last (u 3) (col [1, 5, 9]) (col [1, 2, 3]) (u 3) 0) = past := by decide +kernel
#guard view (kscatter .last (u 3) (col [1, 5, 9]) (col [1, 2, 3]) (u 3) 0) == past

-- a `foR` whose blocks do not cover `m`
def short : String ⊕ (List UInt8 × List UInt8) :=
  .inl "scatter: ix: foR: 1 blocks of 2^10 and a 256-byte pack are not the layout of 1025 elements"
example : view (kscatter .last (u 1025) (col [0, 1, 2]) (col [0, 1, 2]) (u 9) 0) = short := by decide +kernel
#guard view (kscatter .last (u 1025) (col [0, 1, 2]) (col [0, 1, 2]) (u 9) 0) == short

/-- `Coc.encodeAt lgEnc 8` of the words `ws`, as `view` shows an answer. -/
def enc8 (ws : List UInt64) : String ⊕ (List UInt8 × List UInt8) :=
  let r := Coc.encodeAt Column.lgEnc 1 (u 8) (ws.foldl (init := .empty) fun acc w => Column.pushBits acc w 8)
  .inr (r.1.data.toList, r.2.data.toList)
-- `pos` (PLAN 6.13), the positions read as the loop index. S1: `ix = pos` at `m = n` answers `e`; at `m < n` the rest
-- of the cells keep `fill`; at `m > n` row `n` is the error
example : view (kscatter .last (u 3) .pos (col [10, 11, 12]) (u 3) 7) = enc8 [10, 11, 12] := by decide +kernel
#guard view (kscatter .last (u 3) .pos (col [10, 11, 12]) (u 3) 7) == enc8 [10, 11, 12]
example : view (kscatter .last (u 2) .pos (col [10, 11]) (u 4) 7) = enc8 [10, 11, 7, 7] := by decide +kernel
#guard view (kscatter .last (u 2) .pos (col [10, 11]) (u 4) 7) == enc8 [10, 11, 7, 7]
def posPast : String ⊕ (List UInt8 × List UInt8) := .inl "scatter: index 3 at row 3 is not below n = 3"
example : view (kscatter .last (u 4) .pos .pos (u 3) 0) = posPast := by decide +kernel
#guard view (kscatter .last (u 4) .pos .pos (u 3) 0) == posPast
-- `e = pos` writes each row's number at its index: the inverse of the permutation `2 0 1` (RANK)
example : view (kscatter .last (u 3) (col [2, 0, 1]) .pos (u 3) 9) = enc8 [1, 2, 0] := by decide +kernel
#guard view (kscatter .last (u 3) (col [2, 0, 1]) .pos (u 3) 9) == enc8 [1, 2, 0]

-- the `Op` combines a cell with each row naming it, in row order, starting from `fill`. No collision: `add` adds each
-- value to `fill` once
example : view (kscatter .add (u 3) (col [2, 0, 1]) (col [5, 6, 7]) (u 3) 1) = enc8 [7, 8, 6] := by decide +kernel
#guard view (kscatter .add (u 3) (col [2, 0, 1]) (col [5, 6, 7]) (u 3) 1) == enc8 [7, 8, 6]
-- collisions under `add`: cell 0 is `7 + 11`, cell 2 `7 + 10 + 12` (under `.last` the same rows give `wrote`)
example : view (kscatter .add (u 3) (col [2, 0, 2]) (col [10, 11, 12]) (u 4) 7) = enc8 [18, 7, 29, 7] := by
  decide +kernel
#guard view (kscatter .add (u 3) (col [2, 0, 2]) (col [10, 11, 12]) (u 4) 7) == enc8 [18, 7, 29, 7]
-- an `Op.eval` error reaches the caller, named with its row: `100 / 5`, then `/ 0`
def divZero : String ⊕ (List UInt8 × List UInt8) := .inl "scatter: Op.div: integer division by 0 at row 1"
example : view (kscatter .div (u 2) (col [0, 0]) (col [5, 0]) (u 1) 100) = divZero := by decide +kernel
#guard view (kscatter .div (u 2) (col [0, 0]) (col [5, 0]) (u 1) 100) == divZero
-- an op reading its divisor from the cell is refused before any row (`Op.readsDivisor`)
def rdivOp : String ⊕ (List UInt8 × List UInt8) := .inl "scatter: rdiv and rmod divide by the cell, which no row test sees"
example : view (kscatter .rdiv (u 2) (col [0, 0]) (col [5, 7]) (u 1) 100) = rdivOp := by decide +kernel
#guard view (kscatter .rdiv (u 2) (col [0, 0]) (col [5, 7]) (u 1) 100) == rdivOp
-- no rows: `n` cells of `fill`, none at `n = 0`
example : view (kscatter .add (u 0) (col []) (col []) (u 0) 7) = enc8 [] := by decide +kernel
#guard view (kscatter .add (u 0) (col []) (col []) (u 0) 7) == enc8 []
example : view (kscatter .add (u 0) (col []) (col []) (u 2) 7) = enc8 [7, 7] := by decide +kernel
#guard view (kscatter .add (u 0) (col []) (col []) (u 2) 7) == enc8 [7, 7]

/-- The parity of each of the first `m` rows: index `k % 2`, so every row collides with the rows of its parity. -/
def parityWords (m : Nat) : Array UInt64 := ((List.range m).map fun k => (k % 2).toUInt64).toArray
def parity (m : Nat) : Enc := col (parityWords m).toList
/-- `scatterWords`, the Lean body's fold, of the parity index and the positions `0 .. m`, run compiled. -/
def parityModel (op : Op) (m : Nat) : Option (List UInt64) :=
  (scatterWords op (parityWords m) ((List.range m).map Nat.toUInt64).toArray 2 0).toOption.map (·.toList)
-- block boundaries: the rows of one cell span the 1024-row blocks. `add` of the positions: `0 + 2 + .. + 1022`,
-- `1 + 3 + .. + 1023`, and at 1025 rows `+ 1024` on cell 0; `last` keeps the last even and the last odd row.
-- Encoding a 1024-row column is more than `decide +kernel` reduces (as `AscTest`'s `pview` notes), so the Lean side
-- of each pair is the body's `scatterWords` run compiled against the same literal, the `#guard` beside it the Rust
#guard parityModel .add 1024 == some [261632, 262144]
#guard view (kscatter .add (u 1024) (parity 1024) .pos (u 2) 0) == enc8 [261632, 262144]
#guard parityModel .add 1025 == some [262656, 262144]
#guard view (kscatter .add (u 1025) (parity 1025) .pos (u 2) 0) == enc8 [262656, 262144]
#guard parityModel .last 1024 == some [1022, 1023]
#guard view (kscatter .last (u 1024) (parity 1024) .pos (u 2) 0) == enc8 [1022, 1023]
#guard parityModel .last 1025 == some [1024, 1023]
#guard view (kscatter .last (u 1025) (parity 1025) .pos (u 2) 0) == enc8 [1024, 1023]

-- an `e` with outliers (every 97th word `k * 2 ^ 30`) into 5000 cells, the answer and both arguments
-- several blocks: indices out of order with repeats, a permutation, and a sparse one; the Lean side `scatterWords` run
-- compiled under each op, the Rust beside it
def spikyE (m : Nat) : Array UInt64 :=
  (Array.range m).map fun k => (1000 + k * 31 % 777 + if k % 97 = 5 then k * 2 ^ 30 else 0).toUInt64
def idxs : List (Array UInt64) := [(Array.range 4000).map fun k => (k * 7919 % 900 + k % 3 * 1500).toUInt64,
  (Array.range 5000).map fun k => (k * 2654435761 % 5000).toUInt64, (Array.range 40).map fun k => (k * 117).toUInt64]
#guard idxs.all fun is => [Op.last, .add, .sub, .min, .first].all fun op =>
  view (kscatter op (USize.ofNat is.size) (col is.toList) (col (spikyE is.size).toList) (u 5000) 9) ==
    view (wordsFoR <$> scatterWords op is (spikyE is.size) 5000 9)

-- a plain write of 3000 rows (3 blocks and a tail) through the positions, as `.pos` and as the column `0 .. 2999`, answers
-- the blocks of `e` as they stand, with outliers or without: the Rust against the Lean fold, compiled
#guard [spikyE 3000, (Array.range 3000).map fun k => (3 * k + 1).toUInt64].all fun es =>
  [(.pos : Enc), col ((List.range 3000).map Nat.toUInt64)].all fun ix =>
  view (kscatter .last (u 3000) ix (col es.toList) (u 3000) 9) ==
    view (wordsFoR <$> scatterWords .last ((Array.range 3000).map Nat.toUInt64) es 3000 9)

-- `last`, each group's last row in group order: the positions scattered to `kseen`'s `g` under `.last`. `A B B` (in
-- `kasc` order, as `kseen` takes it) has `g = 0 1 1` (2 groups), so `last = 0 2`
def lastABB : Except String Enc := do
  let (_, g, _) ← kseen (u 3) [(.atom .i64, wordsFoR #[1, 2, 2])]
  kscatter .last (u 3) g .pos (u 2) 0
example : view lastABB = enc8 [0, 2] := by decide +kernel
#guard view lastABB == enc8 [0, 2]

-- under `.last` a null moves as a value: cell 2 keeps row 2's null, cell 0 row 1's 11, cells 1 and 3 the fill
example : view (kscatter .last (u 3) (col [2, 0, 2]) (ncol [10, 11, 0] [2]) (u 4) 7) = view (.ok (ncol [11, 7, 0, 7] [2])) := by
  decide +kernel
#guard view (kscatter .last (u 3) (col [2, 0, 2]) (ncol [10, 11, 0] [2]) (u 4) 7) == view (.ok (ncol [11, 7, 0, 7] [2]))

-- a later value overwrites a null: the cell is no longer null
example : view (kscatter .last (u 2) (col [0, 0]) (ncol [0, 4] [0]) (u 1) 7) = view (.ok (col [4])) := by decide +kernel
#guard view (kscatter .last (u 2) (col [0, 0]) (ncol [0, 4] [0]) (u 1) 7) == view (.ok (col [4]))

-- any other op has no answer at a null; a null index names no cell
def nulAdd : String ⊕ (List UInt8 × List UInt8) := .inl "scatter: e under op 0: row 1 is null, and a null names no row"
example : view (kscatter .add (u 2) (col [0, 0]) (ncol [1, 0] [1]) (u 1) 0) = nulAdd := by decide +kernel
#guard view (kscatter .add (u 2) (col [0, 0]) (ncol [1, 0] [1]) (u 1) 0) == nulAdd
def nulIx : String ⊕ (List UInt8 × List UInt8) := .inl "scatter: ix: row 0 is null, and a null names no row"
example : view (kscatter .last (u 2) (ncol [0, 1] [0]) (col [1, 2]) (u 2) 0) = nulIx := by decide +kernel
#guard view (kscatter .last (u 2) (ncol [0, 1] [0]) (col [1, 2]) (u 2) 0) == nulIx


-- `colConst`: no row, so every answer block is `fill` from no row (`Moving::konst`), over three blocks and a part
example : (scatterWords .last #[] #[] 3 7).toOption = some #[7, 7, 7] := by decide
#guard (match kscatter .last 0 .pos .pos 3100 7 with | .ok e => (e.raw .i64 3100).toList == List.replicate 3100 7 | _ => false)
-- indices in the second block only: the first and third are the fill from no row, the second holds the two writes
#guard (match kscatter .last (u 2) (col [1500, 1600]) (col [5, 6]) (u 3100) 7 with
  | .ok e => (e.raw .i64 3100).toList == (List.range 3100).map fun i => if i = 1500 then 5 else if i = 1600 then 6 else 7 | _ => false)

end Rel.Kernel.ScatterTest
