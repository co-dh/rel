module

public import Rel.Kernel.Scan
public meta import Rel.Kernel.Op
public meta import Rel.Kernel.Scan
public meta import Rel.Kernel.Scatter

@[expose] public section

/-! The part of `Rel.Kernel.ScanTest` the Rel kernels reach; `Rel.Kernel.ScanTest` imports it. -/



namespace Rel.Kernel

/-- An answer's words, `[]` at an error: `Except` has no `DecidableEq`, a `List` does. -/
private def kwords : Except String (Array UInt64) → List UInt64
  | .ok a => a.toList
  | .error _ => []
/-- `kscan`'s answer read back at `long`, `[]` at an error. -/
private def kread (r : Except String (Enc × Option UInt64)) : List UInt64 := match r with
  | .ok (e, _) => (e.raw .i64 4).toList
  | .error _ => []

/-- Rows 0 and 2 start a segment; the seed is 100 on every row, the folded column `1 2 3 4`. -/
private def kseg : Enc := .foR (Coc.bools 4 (· % 2 == 0)).1 (Coc.bools 4 (· % 2 == 0)).2
/-- A lock-step call's sources: `n` and the column of each. -/
private def ks (n : USize) (es : List Enc) : List (USize × Enc) := es.map (n, ·)
private def kcols : List (USize × Enc) := ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 100), Coc.encode 8 (Column.packIds 64 4 (· + 1))]

-- The kernel cannot reduce a `USize` (`System.Platform.numBits` is opaque), so `decide` runs `kscan`'s row fold on the
-- rows `kseg` and `kcols` hold and `#guard` runs the Rust on the columns: `100+1, 101+2 | 100+3, 103+4`
example : kwords ((List.range 4).foldlM (kscanRow .add #[1, 0, 1, 0] #[100, 100, 100, 100] [#[1, 2, 3, 4]]) #[]) =
    [101, 103, 103, 107] := by decide
#guard kread (kscan .add false .i64 .i64 4 kseg kcols) = [101, 103, 103, 107]
-- a per-row chain with every row its own segment (`seg = none`): `(s + 1) + (x + 1)`, then `+ 10`
example : (chain [(.add, 1), (.add, 10)] 5).toOption = some 16 := by decide
#guard kread (kscan .add false .i64 .i64 4 none kcols [(.add, 1)] [(.add, 10)]) = [113, 114, 115, 116]
#guard (kscan .add false .i64 .i64 4 none kcols [(.div, 1)]).toBool = false
-- a constant divisor is a post step (`rdiv`, `rmod`): `(100 + x) / 3 % 5` for `x = 1 … 4` is `33 34 34 34 % 5`; a
-- divisor `0` is refused where a row exists (`Op.stepFails`), and passes at `n = 0`; `rdiv` is no scan's op
example : (chain [(.rdiv, 3), (.rmod, 5)] 101).toOption = some 3 ∧ Op.stepFails .rdiv 0 = true ∧
    Op.stepFails .rmod 3 = false ∧ (chain [(.rdiv, 0)] 7).toBool = false := by decide
#guard kread (kscan .add false .i64 .i64 4 none kcols [] [(.rdiv, 3), (.rmod, 5)]) = [3, 4, 4, 4]
#guard (kscan .add false .i64 .i64 4 none kcols [] [(.rdiv, 0)]).toBool = false
#guard (kscan .add false .i64 .i64 4 none kcols [] [(.rmod, 0)]).toBool = false
#guard (kscan .add false .i64 .i64 0 none (ks 0 (kcols.map (·.2))) [] [(.rdiv, 0)]).toBool = true
#guard (kscan .rdiv false .i64 .i64 4 none kcols).toBool = false
#guard kscanRefuses .rdiv 4 kcols [] [] && !kscanRefuses .rdiv 4 (kcols.take 1) [] [] &&
  !kscanRefuses .add 0 kcols [] [(.rdiv, 0)]
#guard (kscan .rdiv false .i64 .i64 4 none (kcols.take 1)).toBool = true
-- reversed (D.6): the forward fold of every column reversed, read back reversed. Rows 3 and 2 start a segment walking
-- back: `100+4 | 100+3, 103+2 | 100+1`
example : kwords ((List.range 4).foldlM (kscanRow .add #[0, 1, 0, 1] #[100, 100, 100, 100] [#[4, 3, 2, 1]]) #[]) =
    [104, 103, 105, 101] := by decide
#guard kread (kscan .add true .i64 .i64 4 kseg kcols) = [101, 105, 103, 104]
-- an `Op.eval` error reaches the caller: `0 div 0` at row 0, both columns zeros
example : ((List.range 4).foldlM (kscanRow .div #[1, 0, 1, 0] #[0, 0, 0, 0] [#[0, 0, 0, 0]]) #[]).toBool = false := by
  decide
#guard (kscan .div false .i64 .i64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0), Coc.encode 8 (Column.packIds 64 4 fun _ => 0)])).toBool = false

/-- `0n`'s word: a `min` from a zero seed carries it, the word being negative as an `i64`. -/
private def knan : Enc := Coc.encode 8 (Column.packIds 64 4 fun i => [1, 0xfff8000000000000, 3, 2][i]!)
-- a NaN word both ways: forward `0, 0 min 0n | 0, 0 min 2`, reversed rows `0 | 0, 0 min 0n | 0`
example : kwords ((List.range 4).foldlM (kscanRow .min #[1, 0, 1, 0] #[0, 0, 0, 0] [#[1, 0xfff8000000000000, 3, 2]])
    #[]) = [0, 0xfff8000000000000, 0, 0] := by decide
example : kwords ((List.range 4).foldlM (kscanRow .min #[0, 1, 0, 1] #[0, 0, 0, 0] [#[2, 3, 0xfff8000000000000, 1]])
    #[]) = [0, 0, 0xfff8000000000000, 0] := by decide
#guard kread (kscan .min false .i64 .i64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0), knan])) =
  [0, 0xfff8000000000000, 0, 0]
#guard kread (kscan .min true .i64 .i64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0), knan])) =
  [0, 0xfff8000000000000, 0, 0]
-- the float path on the same words: a NaN is the least float (`fmin`), and `0.0` is the word 0
#guard kread (kscan .fmin false .f64 .f64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0),
  Coc.encode 8 (Column.packIds 64 4 fun i => [0x3ff0000000000000, 0xfff8000000000000, 0x4008000000000000, 0x4000000000000000][i]!)])) =
  [0, 0xfff8000000000000, 0, 0]

/-- A boolean answer read back at `boolean`, `[]` unless it is a `foR` (D.5: a boolean is a `foR` of `u1`). -/
private def kbool (r : Except String (Enc × Option UInt64)) : List UInt64 := match r with
  | .ok (.foR m p, _) => ((Enc.foR m p : Enc).raw .u1 4).toList
  | _ => []
-- a compare answers a boolean: forward `100>1, 1>2 | 100>3, 1>4`; reversed rows `100>4 | 100>3, 1>2 | 100>1`
example : kwords ((List.range 4).foldlM (kscanRow .gt #[1, 0, 1, 0] #[100, 100, 100, 100] [#[1, 2, 3, 4]]) #[]) =
    [1, 0, 1, 0] := by decide
example : kwords ((List.range 4).foldlM (kscanRow .gt #[0, 1, 0, 1] #[100, 100, 100, 100] [#[4, 3, 2, 1]]) #[]) =
    [1, 1, 0, 1] := by decide
#guard kbool (kscan .gt false .i64 .u1 4 kseg kcols) = [1, 0, 1, 0]
#guard kbool (kscan .gt true .i64 .u1 4 kseg kcols) = [1, 0, 1, 1]
-- a boolean answer cut to its low bit: `add` of `1 2 3 4` from 100 at rows 0 and 2 is `101 103 103 107`
#guard kbool (kscan .add false .i64 .u1 4 kseg kcols) = [1, 1, 1, 1]

/-- `$` (`Op.cast s t`) as a map over the `n` words `ws` of a `w`-byte column read at `s`, every row a segment: the
    row model by `decide`, the Rust by `#guard`. `2^63` is a row with no image. -/
private def castRows (s t : QAtomicType) (ws : List UInt64) : List UInt64 :=
  kwords ((List.range ws.length).foldlM (kscanRow (.cast s t) (ws.map fun _ => 1).toArray ws.toArray [ws.toArray]) #[])
private def castRun (s t : QAtomicType) (w : Nat) (ws : List UInt64) : List UInt64 :=
  let c : Enc := Coc.encode w.toUSize (Column.packIds (8 * w) ws.length fun i => (ws.getD i 0).toNat)
  match kscan (.cast s t) false s t (USize.ofNat ws.length) (some <| .foR (Coc.bools ws.length fun _ => true).1
      (Coc.bools ws.length fun _ => true).2) (ks (USize.ofNat ws.length) [c, c]) with
  | .ok (e, _) => (e.raw .i64 (USize.ofNat ws.length)).toList
  | .error _ => []
-- `i64 → f64` at 0, ±1, -7, 2^53, 2^53 + 1 (no image), 2^62, the null, 2^63 - 1 (no image)
private def i64s : List UInt64 := [0, 1, (-1 : Int64).toUInt64, (-7 : Int64).toUInt64, 9007199254740992,
  9007199254740993, 4611686018427387904, 0x8000000000000000, 0x7fffffffffffffff]
private def i64f64 : List UInt64 := [0, 0x3ff0000000000000, 0xbff0000000000000, 0xc01c000000000000,
  0x4340000000000000, 0x8000000000000000, 0x43d0000000000000, 0x8000000000000000, 0x8000000000000000]
example : castRows .i64 .f64 i64s = i64f64 := by decide
#guard castRun .i64 .f64 8 i64s = i64f64
-- `i32 → i64` at -5, 0, the `i32` null (no image), `2^31 - 1`; `f32 → f64` at 1.5, the least subnormal, `inf` and
-- `-0` (to `+0`)
example : castRows .i32 .i64 [0xfffffffb, 0, 0x80000000, 0x7fffffff] =
    [0xfffffffffffffffb, 0, 0x8000000000000000, 0x7fffffff] := by decide
#guard castRun .i32 .i64 4 [0xfffffffb, 0, 0x80000000, 0x7fffffff] =
    [0xfffffffffffffffb, 0, 0x8000000000000000, 0x7fffffff]
example : castRows .f32 .f64 [0x3fc00000, 1, 0x7f800000, 0x80000000] =
    [0x3ff8000000000000, 0x36a0000000000000, 0x8000000000000000, 0] := by decide
#guard castRun .f32 .f64 4 [0x3fc00000, 1, 0x7f800000, 0x80000000] =
    [0x3ff8000000000000, 0x36a0000000000000, 0x8000000000000000, 0]
-- a `foR` boolean is a `seg` and a boolean column: the compare's own answer `1 0 1 0` segments as `kseg` does, and
-- reversed, `or` of it with itself carries row 2's `1` back into row 1: rows `0 | 1|1, 1|0 | 1|1`
#guard kread (kscan .gt false .i64 .u1 4 kseg kcols >>= fun g => kscan .add false .i64 .i64 4 g.1 kcols) =
  [101, 103, 103, 107]
example : kwords ((List.range 4).foldlM (kscanRow .or #[0, 1, 0, 1] #[0, 1, 0, 1] [#[0, 1, 0, 1]]) #[]) =
    [0, 1, 1, 1] := by decide
#guard kbool (kscan .gt false .i64 .u1 4 kseg kcols >>= fun g => kscan .or true .u1 .u1 4 g.1 (ks 4 [g.1, g.1])) =
  [1, 1, 1, 0]

-- `pos` (PLAN 6.13) as the seed: row `i` reads `i`, `0+1, 1+2 | 2+3, 5+4`
example : (Enc.raw .i64 (USize.ofNat32 4 (by decide)) .pos).toList = [0, 1, 2, 3] := by decide +kernel
example : kwords ((List.range 4).foldlM (kscanRow .add #[1, 0, 1, 0] #[0, 1, 2, 3] [#[1, 2, 3, 4]]) #[]) =
    [1, 3, 5, 9] := by decide
#guard kread (kscan .add false .i64 .i64 4 kseg (ks 4 [.pos, Coc.encode 8 (Column.packIds 64 4 (· + 1))])) = [1, 3, 5, 9]
-- `pos` is `i64` only: as `seg` (read as booleans) and read at `i32` it holds no raw elements, the error
example : (Enc.raw .u1 (USize.ofNat32 4 (by decide)) .pos).size = 0 := by decide +kernel
#guard (kscan .add false .i64 .i64 4 (some .pos) kcols).toBool = false
#guard (kscan .add false .i32 .i64 4 kseg (ks 4 [.pos])).toBool = false

-- The fold result: the word of the row the fold visits last, read off the row fold `out` (in fold order) as its last
-- word cut to the answer type, and `none` with no rows. Forward and segmented: row 3, `103+4`
example : ((List.range 4).foldlM (kscanRow .add #[1, 0, 1, 0] #[100, 100, 100, 100] [#[1, 2, 3, 4]]) #[]).toOption.map
    (·.back?) = some (some 107) := by decide
#guard (kscan .add false .i64 .i64 4 kseg kcols).toOption.map (·.2) = some (some 107)
-- reversed: the fold visits row 0 last, `100+1`
example : ((List.range 4).foldlM (kscanRow .add #[0, 1, 0, 1] #[100, 100, 100, 100] [#[4, 3, 2, 1]]) #[]).toOption.map
    (·.back?) = some (some 101) := by decide
#guard (kscan .add true .i64 .i64 4 kseg kcols).toOption.map (·.2) = some (some 101)
-- no rows: no row is visited, so there is no fold result
example : ((List.range 0).foldlM (kscanRow .add #[] #[] [#[]]) #[]).toOption.map (·.back?) = some none := by decide
#guard (kscan .add false .i64 .i64 0 (some .pos) (ks 0 [.pos, .pos])).toOption.map (·.2) = some none
-- at a float type: `fneg` of row 3's `4.0` is `-4.0`, the sign bit flipped
example : ((List.range 4).foldlM (kscanRow .fneg #[1, 0, 1, 0] #[0, 0, 0, 0]
    [#[0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000]]) #[]).toOption.map (·.back?) =
    some (some 0xc010000000000000) := by decide
#guard (kscan .fneg false .f64 .f64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0), Coc.encode 8 (Column.packIds 64 4
  fun i => [0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000][i]?.getD 0)])).toOption.map (·.2) =
  some (some 0xc010000000000000)
-- at a narrower answer type: the 64-bit accumulator `2^32 + 107` read at `int` is `107`
example : ((List.range 4).foldlM (kscanRow .add #[1, 0, 1, 0] #[0x100000064, 0x100000064, 0x100000064, 0x100000064]
    [#[1, 2, 3, 4]]) #[]).toOption.map (·.back?.map fun v => UInt64.ofNat (v.toNat % 2 ^ 32)) = some (some 107) := by
  decide
#guard (kscan .add false .i64 .i32 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0x100000064), Coc.encode 8 (Column.packIds 64 4 (· + 1))])).toOption.map
  (·.2) = some (some 107)

-- Compares against a constant over several blocks: `Tab.comp`'s `p < n` of 81 × 729, each of the `n` rows before its
-- `m` partners. The expected rows are plain arithmetic: this many rows are past a `decide` of the row fold.
private def kperm : Array Nat := (Array.range 81).flatMap fun g => #[g] ++ (Array.range 729).map (81 + 729 * g + ·)
/-- `kperm`'s rows `f` encoded as the writer encodes a kernel's answer (`Coc.encode 8`). -/
private def kpermCol (f : Nat → Nat) : Enc :=
  Coc.encode 8 (Column.packIds 64 kperm.size fun i => f (kperm[i]?.getD 0))
#guard (kscan .lt false .i64 .u1 (USize.ofNat kperm.size) (some <| .foR (Coc.bools kperm.size fun _ => true).1
    (Coc.bools kperm.size fun _ => true).2) (ks (USize.ofNat kperm.size) [kpermCol id, kpermCol fun _ => 81])).toOption.map
  (fun r => (r.1.raw .u1 (USize.ofNat kperm.size)).toList) = some (kperm.toList.map fun v => if v < 81 then 1 else 0)
-- every compare at, below and above 81, the constant on either side: each row's bit is `Op.eval` of its two
-- words, run compiled
private def kconst (v : Nat) : Enc := kpermCol fun _ => v
#guard [80, 81, 82].all fun v => [Op.eq, .ne, .lt, .le, .gt, .ge].all fun op => [false, true].all fun sw =>
  (kscan op false .i64 .u1 (USize.ofNat kperm.size) (some <| .foR (Coc.bools kperm.size fun _ => true).1
    (Coc.bools kperm.size fun _ => true).2) (ks (USize.ofNat kperm.size) (if sw then [kconst v, kpermCol id] else [kpermCol id, kconst v]))).toOption.map
  (fun r => (r.1.raw .u1 (USize.ofNat kperm.size)).toList) == some (kperm.toList.map fun p =>
    (op.eval (if sw then v else p).toUInt64 (if sw then p else v).toUInt64).toOption.getD 2)

-- Past a block, `#guard` only: 3000 rows, a segment starting at every thousandth row and at `i % 37 = 3`, the seed and
-- the folded column with outliers (every 97th word), each op's answer against `kscanRow`'s fold run compiled
private def kn : Nat := 3000
private def kstarts : Array UInt64 := (Array.range kn).map fun i => if i % 1000 = 0 || i % 37 = 3 then 1 else 0
private def kspiky (k : Nat) : Array UInt64 :=
  (Array.range kn).map fun i => (if i % 97 = k then i * 2 ^ 33 else i * 7919 % 5000 + k).toUInt64
private def kfoR (ws : Array UInt64) : Enc :=
  Coc.encode 8 (Column.packIds 64 ws.size fun i => (ws[i]?.getD 0).toNat)
#guard [Op.add, .sub, .min, .max, .last, .and, .or, .lt, .eq].all fun op =>
  (kscan op false .i64 .i64 (USize.ofNat kn) (some <| .foR (Coc.bools kn fun i => kstarts[i]? == some 1).1
    (Coc.bools kn fun i => kstarts[i]? == some 1).2) (ks (USize.ofNat kn) [kfoR (kspiky 5), kfoR (kspiky 11)])).toOption.map
    (fun r => (r.1.raw .i64 (USize.ofNat kn)).toList) ==
  ((List.range kn).foldlM (kscanRow op kstarts (kspiky 5) [kspiky 11]) #[]).toOption.map (·.toList)
-- a map (every row its own segment) against its op's unit, on either side, answers whole blocks of the other column as
-- they stand (3 blocks and a tail, the other column with outliers): the Rust moves them, the row fold computes them
#guard [(Op.add, 0), (.sub, 0), (.mul, 1), (.last, 0)].all fun (op, u) =>
  [(Array.replicate kn u, kspiky 5), (kspiky 5, Array.replicate kn u)].all fun (a, b) =>
  (kscan op false .i64 .i64 (USize.ofNat kn) none (ks (USize.ofNat kn) [kfoR a, kfoR b])).toOption.map
    (fun r => (r.1.raw .i64 (USize.ofNat kn)).toList) ==
  ((List.range kn).foldlM (kscanRow op (Array.replicate kn 1) a [b]) #[]).toOption.map (·.toList)

-- `.first` over several sources and no chain is a **stream**: the sources one after the other, their row counts summing
-- to `n`, a null row of a source a null row of the answer. Sources of 3, 0 and 2 rows, then each of the four null cases:
-- `wordsFoR ws nul` is a column of words `ws` with the rows of `nul` null
private def kstream (n₁ n₂ : USize) (a b : Enc) : Except String (Enc × Option UInt64) :=
  kscan .first false .i64 .i64 (n₁ + n₂) none [(n₁, a), (n₂, b)]
private def knul (r : Except String (Enc × Option UInt64)) (n : Nat := 5) : List (Option UInt64) := match r with
  | .ok (e, _) => (Column.foROpt (match e with | .foR m _ => m | _ => .empty) (match e with | .foR _ p => p | _ => .empty)
      (Column.blockStarts (match e with | .foR m _ => m | _ => .empty)) · ) |> fun f => (List.range n).map f
  | .error _ => []
private def kx (nul : Array Nat) : Enc := wordsFoR #[1, 2, 3] (packOf 3 (nul.contains ·))
private def ky (nul : Array Nat) : Enc := wordsFoR #[4, 5] (packOf 2 (nul.contains ·))
-- neither: `1 2 3 4 5`; first only: row 1; second only: row 3 (`y`'s row 0); both: rows 1 and 4
#guard knul (kstream 3 2 (kx #[]) (ky #[])) = [some 1, some 2, some 3, some 4, some 5]
#guard knul (kstream 3 2 (kx #[1]) (ky #[])) = [some 1, none, some 3, some 4, some 5]
#guard knul (kstream 3 2 (kx #[]) (ky #[0])) = [some 1, some 2, some 3, none, some 5]
#guard knul (kstream 3 2 (kx #[1]) (ky #[1])) = [some 1, none, some 3, some 4, none]
-- the counts must sum to `n`, and a lock-step call refuses a null source row
#guard (kscan .first false .i64 .i64 4 none [(3, kx #[]), (2, ky #[])]).toBool = false
#guard (kscan .add false .i64 .i64 3 none [(3, kx #[1]), (3, kx #[])]).toBool = false

-- `min`/`max` order null below every value (`Op.nulFold`): a null row reads as `i64` max (`min`) or `i64` min (`max`) and
-- its flag folds with `or` or `and`, so `max(0N,5) = 5`, `min(0N,5) = 0N`, `max(0N,0N) = 0N`. `decide` runs the row fold
-- on the words and the flags of the one row, `#guard` the Rust on `wordsFoR` columns (`none` a null row)
example : kwords ((List.range 1).foldlM (kscanRow .max #[1] #[0x8000000000000000] [#[5]]) #[]) = [5] := by decide
example : kwords ((List.range 1).foldlM (kscanRow .and #[1] #[1] [#[0]]) #[]) = [0] := by decide
example : kwords ((List.range 1).foldlM (kscanRow .or #[1] #[1] [#[0]]) #[]) = [1] := by decide
example : kwords ((List.range 1).foldlM (kscanRow .and #[1] #[1] [#[1]]) #[]) = [1] := by decide
private def kno (op : Op) (a b : List (Option UInt64)) (noMin : Bool := false) : List (Option UInt64) :=
  let n := a.length
  let col (l : List (Option UInt64)) : Enc := wordsFoR (l.map (·.getD 0)).toArray (packOf n fun i => (l[i]?.getD (some 0)).isNone)
  knul (kscan op false .i64 .i64 (USize.ofNat n) none [(USize.ofNat n, col a), (USize.ofNat n, col b)] [] [] false noMin) n
-- under `noMin` a null row passes, though `max` of two nulls leaves the word 2^63 under its flag
#guard kno .max [none] [none] true = [none]
#guard kno .max [none, some 5] [none, some 3] true = [none, some 5]
#guard kno .max [none] [some 5] = [some 5]
#guard kno .min [none] [some 5] = [none]
#guard kno .max [none] [none] = [none]
#guard kno .min [none] [none] = [none]
#guard kno .min [some 3] [some 8] = [some 3]
-- a null on the seed side, the other side, both and neither, in one call
#guard kno .max [none, some 5, none, some 3] [some 5, none, none, some 8] = [some 5, some 5, none, some 8]
#guard kno .min [none, some 5, none, some 3] [some 5, none, none, some 8] = [none, none, none, some 3]

-- `null` (owner decision: a null is the flagged block's all-ones residual, scanned and compared): `[5, null, 7]` is one
-- block, frame 5, width 2, residuals `[0, 3, 2]`, flag set, and the answer is `[0, 1, 0]`; the null's residual would
-- decode to `8`, a value. `decide` runs the row fold on the flags, `#guard` the Rust on the encoded column.
example : kwords ((List.range 3).foldlM (kscanRow .null #[1, 1, 1] #[0, 1, 0] []) #[]) = [0, 1, 0] := by decide
private def kflag (fl : Array UInt64) : Enc := wordsFoR (fl.mapIdx fun i f => if f = 0 then (5 + i % 4).toUInt64 else 0) (nulMap fl)
private def knulRead (fl : Array UInt64) : Option (List UInt64) :=
  (kscan .null false .i64 .i64 (USize.ofNat fl.size) none [(USize.ofNat fl.size, kflag fl)]).toOption.map fun r => (r.1.raw .i64 (USize.ofNat fl.size)).toList
#guard knulRead #[0, 1, 0] = some [0, 1, 0]
-- none, some and all null, in one block and across the 1024-row block boundary
#guard [1, 3, 1000, 1024, 1025, 2500].all fun n =>
  [Array.replicate n 0, (Array.range n).map fun i => if i % 7 = 2 then 1 else 0, Array.replicate n 1].all fun fl =>
    knulRead fl == some fl.toList
-- a null in the last row of a block and the first of the next
#guard knulRead ((Array.range 2048).map fun i => if i = 1023 ∨ i = 1024 then 1 else 0) ==
  some (((Array.range 2048).map fun i => if i = 1023 ∨ i = 1024 then 1 else 0).toList)
-- a null in the SECOND column refuses (only the seed is read as flags)
#guard (kscan .null false .i64 .i64 3 none [(3, kflag #[0, 0, 0]), (3, kflag #[0, 1, 0])]).toBool = false

-- `noMin`: `[5 + 0, (2^63 - 1) + 1]` holds the word 2^63 at row 1; refused only when asked, and a null row passes
example : (wordsOpt "kscan" #[5, 0x8000000000000000] .empty).toBool = false ∧
    (List.range 2).find? (fun i => !Column.bitAt .empty i && #[5, 0x8000000000000000][i]?.getD 0 == (0x8000000000000000 : UInt64)) =
      some 1 := by decide
private def kmin (noMin : Bool) : Except String (Enc × Option UInt64) :=
  kscan .add false .i64 .i64 2 none (ks 2 [wordsFoR #[5, 0x7fffffffffffffff], wordsFoR #[0, 1]]) [] [] false noMin
#guard (match kmin true with
  | .error e => e == "kscan: row 1 holds the word 2^63, which a nullable column reads as null"
  | .ok _ => false)
-- two such rows read backwards: the error names the smallest answer row
#guard (match kscan .add true .i64 .i64 2 none (ks 2 [wordsFoR #[0x7fffffffffffffff, 0x7fffffffffffffff],
    wordsFoR #[1, 1]]) [] [] false true with
  | .error e => e == "kscan: row 0 holds the word 2^63, which a nullable column reads as null"
  | .ok _ => false)
#guard (kmin false).toOption.map (fun r => (r.1.raw .i64 2).toList) = some [5, 0x8000000000000000]
#guard (kscan .add false .i64 .i64 2 none (ks 2 [wordsFoR #[5, 6], wordsFoR #[0, 1]]) [] [] false true).toOption.map
  (fun r => (r.1.raw .i64 2).toList) = some [5, 7]

-- P1: `div`/`mod`/`rdiv`/`rmod` floored division across all four sign combinations, `i64::MIN / -1`, `d = ±1`, exact division
private def p1xs : Array UInt64 := #[(-7 : Int64).toUInt64, (-7 : Int64).toUInt64, 7, 7, (-6 : Int64).toUInt64, 6,
  0x8000000000000000, 0x8000000000000000, (-5 : Int64).toUInt64, 5]
private def p1ys : Array UInt64 := #[3, (-3 : Int64).toUInt64, 3, (-3 : Int64).toUInt64, 3, (-3 : Int64).toUInt64,
  (-1 : Int64).toUInt64, 1, 1, (-1 : Int64).toUInt64]
#guard [Op.div, .mod].all fun op =>
  (kscan op false .i64 .i64 (USize.ofNat p1xs.size) none (ks (USize.ofNat p1xs.size) [kfoR p1xs, kfoR p1ys])).toOption.map
    (fun r => (r.1.raw .i64 (USize.ofNat p1xs.size)).toList) ==
  ((List.range p1xs.size).foldlM (kscanRow op (Array.replicate p1xs.size 1) p1xs [p1ys]) #[]).toOption.map (·.toList)
#guard kread (kscan .add false .i64 .i64 4 none (ks 4 [kfoR #[(-7 : Int64).toUInt64, 7, 0x8000000000000000, (-6 : Int64).toUInt64],
    kfoR #[0, 0, 0, 0]]) [] [(.rdiv, (-3 : Int64).toUInt64)]) =
  [2, (-3 : Int64).toUInt64, 3074457345618258602, 2]
#guard kread (kscan .add false .i64 .i64 4 none (ks 4 [kfoR #[(-7 : Int64).toUInt64, 7, 0x8000000000000000, (-6 : Int64).toUInt64],
    kfoR #[0, 0, 0, 0]]) [] [(.rmod, (-3 : Int64).toUInt64)]) =
  [(-1 : Int64).toUInt64, (-2 : Int64).toUInt64, (-2 : Int64).toUInt64, 0]
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let a : Array UInt64 := (Array.range n).map fun i =>
    if i % 97 = 5 then 0x8000000000000000 else (Int64.ofInt ((i % 29 : Nat) - 14)).toUInt64
  let b : Array UInt64 := (Array.range n).map fun i =>
    let d : Int64 := (#[(1 : Int64), -1, 3, -3, 7, -7])[i % 6]!
    d.toUInt64
  let seg : Array UInt64 := (Array.range n).map fun i => if i % 3 = 0 then 1 else 0
  let sg := Enc.foR (Coc.bools n fun i => seg[i]? == some 1).1 (Coc.bools n fun i => seg[i]? == some 1).2
  [Op.div, .mod].all fun op => [false, true].all fun rev =>
    let rv := fun x : Array UInt64 => if rev then x.reverse else x
    (kscan op rev .i64 .i64 (USize.ofNat n) (some sg) (ks (USize.ofNat n) [kfoR a, kfoR b])).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow op (rv seg) (rv a) [rv b]) #[]).toOption.map (fun out => (rv out).toList)

-- P2: seg classification (all-0, all-1, start at row 1024, start at row n - 1, 8-byte `foR` seg, `Coc.bools` seg, outliers, both `rev`)
private def p2pat (n : Nat) : Array UInt64 :=
  (Array.range n).map fun i => (if i % 97 = 5 then i * 2 ^ 33 else i * 7919 % 5000 + 5).toUInt64
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let a := p2pat n
  let b := (Array.range n).map fun i => (if i % 97 = 11 then i * 2 ^ 33 else i * 3571 % 4000 + 11).toUInt64
  let s1024 := (Array.range n).map fun i => if i = 1024 then 1 else 0
  let sLast := (Array.range n).map fun i => if i + 1 = n then 1 else 0
  [Array.replicate n 0, Array.replicate n 1, s1024, sLast].all fun seg =>
    let gb : Enc := .foR (Coc.bools n fun i => seg[i]? == some 1).1 (Coc.bools n fun i => seg[i]? == some 1).2
    let gf : Enc := kfoR seg
    [gb, gf].all fun g => [false, true].all fun rev =>
      let rv := fun x : Array UInt64 => if rev then x.reverse else x
      (kscan .add rev .i64 .i64 (USize.ofNat n) (some g) (ks (USize.ofNat n) [kfoR a, kfoR b])).toOption.map
        (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
      ((List.range n).foldlM (kscanRow .add (rv seg) (rv a) [rv b]) #[]).toOption.map (fun out => (rv out).toList)

-- P3: constant answer blocks (compares below/above/at min/max, block with outliers, fill-forward, i64::MIN constant)
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let pat : Array UInt64 := (Array.range n).map fun i => (if i % 97 = 5 then 100000 else 100 + (i * 7) % 100).toUInt64
  let ep := kfoR pat
  let seg1 := Array.replicate n (1 : UInt64)
  let imin := Array.replicate n (0x8000000000000000 : UInt64)
  let zeros := Array.replicate n (0 : UInt64)
  ([(50 : UInt64), 100, 100000, 200000].all fun kv =>
    let kc := Array.replicate n kv
    [Op.eq, .ne, .lt, .le, .gt, .ge].all fun op => [false, true].all fun rev =>
      let rv := fun x : Array UInt64 => if rev then x.reverse else x
      (kscan op rev .i64 .u1 (USize.ofNat n) none (ks (USize.ofNat n) [kfoR kc, ep])).toOption.map
        (fun r => (r.1.raw .u1 (USize.ofNat n)).toList) ==
      ((List.range n).foldlM (kscanRow op (rv seg1) (rv kc) [rv pat]) #[]).toOption.map
        (fun out => (rv out).toList.map (· % 2)))
  && [false, true].all fun rev =>
    let rv := fun x : Array UInt64 => if rev then x.reverse else x
    (kscan .first rev .i64 .i64 (USize.ofNat n) (some (.foR (Coc.bools n fun _ => false).1 (Coc.bools n fun _ => false).2))
      (ks (USize.ofNat n) [kfoR imin])).toOption.map (fun r => ((r.1.raw .i64 (USize.ofNat n)).toList, r.2)) ==
    ((List.range n).foldlM (kscanRow .first (rv (Array.replicate n 0 |>.setIfInBounds (if rev then n - 1 else 0) 1)) (rv imin) []) #[]).toOption.map
      (fun out => ((rv out).toList, out.back?))
    && (kscan .add rev .i64 .i64 (USize.ofNat n) (some (.foR (Coc.bools n fun _ => false).1 (Coc.bools n fun _ => false).2))
      (ks (USize.ofNat n) [kfoR imin, kfoR zeros])).toOption.map (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow .add (rv (Array.replicate n 0 |>.setIfInBounds (if rev then n - 1 else 0) 1)) (rv imin) [rv zeros]) #[]).toOption.map
      (fun out => (rv out).toList)

-- P4: 0/1 compare blocks from bitmap (sparse, dense, tie pc=nb/2, source with outliers)
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let sparse : Array UInt64 := (Array.range n).map fun i => if i % 100 = 0 then 5 else 0
  let t12 : Array UInt64 := (Array.range n).map fun i => if i < 12 then 5 else 0
  let t13 : Array UInt64 := (Array.range n).map fun i => if i < 13 then 5 else 0
  let tie : Array UInt64 := (Array.range n).map fun i => if i % 2 = 0 then 5 else 0
  let pat : Array UInt64 := (Array.range n).map fun i => (if i % 97 = 5 then 100000 else (i * 13) % 2000).toUInt64
  let kc := Array.replicate n (5 : UInt64)
  let seg1 := Array.replicate n (1 : UInt64)
  [sparse, t12, t13, tie, pat].all fun d =>
    [Op.eq, .ne, .lt, .gt].all fun op => [false, true].all fun rev =>
      let rv := fun x : Array UInt64 => if rev then x.reverse else x
      (kscan op rev .i64 .u1 (USize.ofNat n) none (ks (USize.ofNat n) [kfoR kc, kfoR d])).toOption.map
        (fun r => ((r.1.raw .u1 (USize.ofNat n)).toList, r.2)) ==
      ((List.range n).foldlM (kscanRow op (rv seg1) (rv kc) [rv d]) #[]).toOption.map
        (fun out => ((rv out).toList.map (· % 2), out.back?.map (· % 2)))

-- P5: shifted block move (`x + c`, `c + x`, `x - c`, `c - x` not shifted, `pre`/`post` `.add`/`.sub`, overflow, `i64::MIN`, outliers)
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let pat : Array UInt64 := (Array.range n).map fun i => (if i % 97 = 5 then 1000000000 else 1000 + (i * 17) % 500).toUInt64
  let c5 := Array.replicate n (5 : UInt64)
  let seg1 := Array.replicate n (1 : UInt64)
  let neg7 := (-7 : Int64).toUInt64
  let neg1 := (-1 : Int64).toUInt64
  [false, true].all fun rev =>
    let rv := fun x : Array UInt64 => if rev then x.reverse else x
    let ep := kfoR pat
    let e5 := kfoR c5
    (kscan .add rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [e5, ep])).toOption.map
      (fun r => ((r.1.raw .i64 (USize.ofNat n)).toList, r.2)) ==
    ((List.range n).foldlM (kscanRow .add (rv seg1) (rv c5) [rv pat]) #[]).toOption.map
      (fun out => ((rv out).toList, out.back?))
    && (kscan .sub rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [ep, e5])).toOption.map
      (fun r => ((r.1.raw .i64 (USize.ofNat n)).toList, r.2)) ==
    ((List.range n).foldlM (kscanRow .sub (rv seg1) (rv pat) [rv c5]) #[]).toOption.map
      (fun out => ((rv out).toList, out.back?))
    && (kscan .sub rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [e5, ep])).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow .sub (rv seg1) (rv c5) [rv pat]) #[]).toOption.map
      (fun out => (rv out).toList)
    && (kscan .add rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [e5, ep]) [(.add, 3)] [(.add, neg7)]).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow .add (rv seg1) (rv (c5.map (· + 3))) [rv (pat.map (· + 3))]) #[]).toOption.map
      (fun out => (rv out).toList.map (· + neg7))
    && (kscan .first rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [ep]) [] [(.add, neg1)]).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    some (pat.toList.map (· + neg1))
    && (kscan .first rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [ep]) [] [(.sub, 10)]).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    some (pat.toList.map (10 - ·))
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let edge : Array UInt64 := (Array.range n).map fun i =>
    if i = 0 then 0x7fffffffffffffff else if i = 1024 then 0x8000000000000005 else ((i * 13 % 100) + 10).toUInt64
  let imin : Array UInt64 := (Array.range n).map fun i => if i = 0 then 0x8000000000000000 else (10 + i % 50).toUInt64
  let c5 := Array.replicate n (5 : UInt64)
  let neg5 := Array.replicate n (-5 : Int64).toUInt64
  let seg1 := Array.replicate n (1 : UInt64)
  [false, true].all fun rev =>
    let rv := fun x : Array UInt64 => if rev then x.reverse else x
    (kscan .add rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [kfoR edge, kfoR c5])).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow .add (rv seg1) (rv edge) [rv c5]) #[]).toOption.map (fun out => (rv out).toList)
    && (kscan .add rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [kfoR edge, kfoR neg5])).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow .add (rv seg1) (rv edge) [rv neg5]) #[]).toOption.map (fun out => (rv out).toList)
    && (kscan .add rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [kfoR imin, kfoR c5])).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow .add (rv seg1) (rv imin) [rv c5]) #[]).toOption.map (fun out => (rv out).toList)

-- P8: `summary` for `pre = [(cmp, k)]` with fold `.add` / `.sub`, `seg` all-0 and mixed, outliers, 2-step `pre`, both `rev`
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let pat : Array UInt64 := (Array.range n).map fun i => (if i % 97 = 5 then 100000 else 100 + (i * 7) % 100).toUInt64
  let zeros := Array.replicate n (0 : UInt64)
  let seg0 := Array.replicate n (0 : UInt64)
  let segMix : Array UInt64 := (Array.range n).map fun i => if i = 2048 then 1 else 0
  let ep := kfoR pat
  let ez := kfoR zeros
  let g0 : Enc := .foR (Coc.bools n fun _ => false).1 (Coc.bools n fun _ => false).2
  let gm : Enc := .foR (Coc.bools n fun i => i = 2048).1 (Coc.bools n fun i => i = 2048).2
  ([Op.eq, .ne, .lt, .le, .gt, .ge].all fun cmp => [(100 : UInt64), 150, 100000].all fun kv =>
    [(seg0, g0), (segMix, gm)].all fun (seg, g) => [false, true].all fun rev =>
      let rv := fun x : Array UInt64 => if rev then x.reverse else x
      let gEff := (Array.range n).map fun i => if (if rev then i + 1 = n else i = 0) then 1 else seg[i]!
      let seedCmp := zeros.map fun z => (cmp.eval kv z).toOption.getD 0
      let patCmp := pat.map fun x => (cmp.eval kv x).toOption.getD 0
      (kscan .add rev .i64 .i64 (USize.ofNat n) (some g) (ks (USize.ofNat n) [ez, ep]) [(cmp, kv)] []).toOption.map
        (fun r => ((r.1.raw .i64 (USize.ofNat n)).toList, r.2)) ==
      ((List.range n).foldlM (kscanRow .add (rv gEff) (rv seedCmp) [rv patCmp]) #[]).toOption.map
        (fun out => ((rv out).toList, out.back?)))
  && [false, true].all fun rev =>
    let rv := fun x : Array UInt64 => if rev then x.reverse else x
    let gEff := (Array.range n).map fun i => if (if rev then i + 1 = n else i = 0) then 1 else 0
    let seed2 := zeros.map fun _ => (1 : UInt64)
    let pat2 := pat.map fun x => if x = 100 then 0 else 1
    (kscan .add rev .i64 .i64 (USize.ofNat n) (some g0) (ks (USize.ofNat n) [ez, ep]) [(.eq, 100), (.not, 0)] []).toOption.map
      (fun r => (r.1.raw .i64 (USize.ofNat n)).toList) ==
    ((List.range n).foldlM (kscanRow .add (rv gEff) (rv seed2) [rv pat2]) #[]).toOption.map (fun out => (rv out).toList)

-- P9: whole-column shift shares `pack` (`v + 1`, `v - 5`, `post = [(.add, 7)]`), source `v` stays intact
#guard [0, 1, 1000, 1024, 2500].all fun n =>
  let v : Array UInt64 := (Array.range n).map fun i => (1000 + (i * 17) % 500).toUInt64
  let ev := kfoR v
  let c1 := Array.replicate n (1 : UInt64)
  let c5 := Array.replicate n (5 : UInt64)
  let seg1 := Array.replicate n (1 : UInt64)
  [false, true].all fun rev =>
    let rv := fun x : Array UInt64 => if rev then x.reverse else x
    (kscan .add rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [ev, kfoR c1])).toOption.map
      (fun r => ((r.1.raw .i64 (USize.ofNat n)).toList, r.2)) ==
    ((List.range n).foldlM (kscanRow .add (rv seg1) (rv v) [rv c1]) #[]).toOption.map (fun out => ((rv out).toList, out.back?))
    && (kscan .sub rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [ev, kfoR c5])).toOption.map
      (fun r => ((r.1.raw .i64 (USize.ofNat n)).toList, r.2)) ==
    ((List.range n).foldlM (kscanRow .sub (rv seg1) (rv v) [rv c5]) #[]).toOption.map (fun out => ((rv out).toList, out.back?))
    && (kscan .first rev .i64 .i64 (USize.ofNat n) none (ks (USize.ofNat n) [ev]) [] [(.add, 7)]).toOption.map
      (fun r => ((r.1.raw .i64 (USize.ofNat n)).toList, r.2)) ==
    some (v.toList.map (· + 7), (if rev then v[0]? else v.back?).map (· + 7))
    && (ev.raw .i64 (USize.ofNat n)).toList == v.toList

-- `ends` (COCQ P6) keeps the last row of each segment, in fold order: `kseg` rows 1 and 3 (`103 107`), one segment from `kseg1` (`110`), reversed rows 3, 1, 0, none at `n = 0`, and a null block under `max` (the null read as the fill, so the ends `5 7`) and `min` (the null carried, so the flag kept)
private def kseg1 : Enc := .foR (Coc.bools 4 (· == 0)).1 (Coc.bools 4 (· == 0)).2
private def kn5 : Enc := Coc.encode 8 (Column.packIds 64 4 fun i => [5, 0, 7, 3][i]?.getD 0) (nulMap #[0, 1, 0, 0])
private def rd (m : USize) (r : Except String (Enc × Option UInt64)) : String := match r with
  | .ok (e, v) => s!"{(e.raw .i64 m).toList} {v} {hasNul e}"
  | .error s => s
#guard rd 2 (kscan .add false .i64 .i64 4 kseg kcols [] [] true) = "[103, 107] (some 107) false"
#guard rd 1 (kscan .add false .i64 .i64 4 kseg1 kcols [] [] true) = "[110] (some 110) false"
#guard rd 3 (kscan .add true .i64 .i64 4 kseg kcols [] [] true) = "[101, 105, 104] (some 101) false"
#guard rd 0 (kscan .add false .i64 .i64 0 (some kseg) (ks 0 [.pos, .pos]) [] [] true) = "[] none false"
#guard rd 4 (kscan .max false .i64 .i64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0), kn5]) [] [] false) = "[5, 5, 7, 7] (some 7) false"
#guard rd 2 (kscan .max false .i64 .i64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 0), kn5]) [] [] true) = "[5, 7] (some 7) false"
#guard rd 4 (kscan .min false .i64 .i64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 9), kn5]) [] [] false) = "[5, 2, 7, 3] (some 3) true"
#guard rd 2 (kscan .min false .i64 .i64 4 kseg (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun _ => 9), kn5]) [] [] true) = "[2, 3] (some 3) true"

-- A chain reads a narrow element zero-extended (`Enc.raw`), not as the signed `-1`: on the column `-1 0 -1 0` at each
-- narrow signed type, `x + 1`, `2 * x`, `0 < x` and `min 0 x` as a `pre` and a `post` chain (`m` is `2 ^ (8 * w)`)
private def kneg (m : UInt64) : List UInt64 := [m - 1, 0, m - 1, 0]
private def knegChains (m : UInt64) : List ((Op × UInt64) × List UInt64) := [((.add, 1), [m, 1, m, 1]),
  ((.mul, 2), [2 * m - 2, 0, 2 * m - 2, 0]), ((.lt, 0), [1, 0, 1, 0]), ((.min, 0), [0, 0, 0, 0])]
example : [0x100, 0x10000, 0x100000000].all (fun m => (knegChains m).all fun (p, r) =>
    (chainAll [p] (kneg m).toArray).toOption.map (·.toList) == some r) := by decide
#guard [(QAtomicType.i8, 1, (0x100 : UInt64)), (.i16, 2, 0x10000), (.i32, 4, 0x100000000)].all fun (s, w, m) =>
  let es := ks 4 [Coc.encode w.toUSize (Column.packIds (8 * w) 4 fun i => ((kneg m)[i]?.getD 0).toNat)]
  (knegChains m).all fun (p, r) =>
    kread (kscan .first false s .i64 4 none es [p]) == r && kread (kscan .first false s .i64 4 none es [] [p]) == r

-- A `mul` chain scales the answer's block step (`kscanStep`): `3 * x` over `x = 1 … 4` is stored at step 3 and reads
-- back whole, as a `post` chain too; a negative factor (`neg`, then `mul 3`) keeps step 1; a product past `2 ^ 64`
-- wraps (`3 * (0x5555555555555556 + i) = 2 + 3 * i`) and keeps step 3
private def kstep (r : Except String (Enc × Option UInt64)) : Nat := match r with
  | .ok (.foR md _, _) => (Column.stepAt md).toNat
  | _ => 0
private def kx4 (b : Nat) : List (USize × Enc) := ks 4 [Coc.encode 8 (Column.packIds 64 4 (b + ·))]
example : [1, 2, 3, 4, 0x5555555555555556].map (fun x => (chain [(.mul, 3)] x).toOption) =
    [some 3, some 6, some 9, some 12, some 2] ∧ (chain [(.neg, 0), (.mul, 3)] 1).toOption = some 0xfffffffffffffffd := by
  decide
#guard kread (kscan .first false .i64 .i64 4 none (kx4 1) [(.mul, 3)]) = [3, 6, 9, 12]
#guard kstep (kscan .first false .i64 .i64 4 none (kx4 1) [(.mul, 3)]) = 3
#guard kread (kscan .first false .i64 .i64 4 none (kx4 1) [] [(.mul, 3)]) = [3, 6, 9, 12]
#guard kstep (kscan .first false .i64 .i64 4 none (kx4 1) [] [(.mul, 3)]) = 3
#guard kread (kscan .first false .i64 .i64 4 none (kx4 1) [(.neg, 0), (.mul, 3)]) =
  [0xfffffffffffffffd, 0xfffffffffffffffa, 0xfffffffffffffff7, 0xfffffffffffffff4]
#guard kstep (kscan .first false .i64 .i64 4 none (kx4 1) [(.neg, 0), (.mul, 3)]) = 1
#guard kread (kscan .first false .i64 .i64 4 none (kx4 0x5555555555555556) [(.mul, 3)]) = [2, 5, 8, 11]
#guard kstep (kscan .first false .i64 .i64 4 none (kx4 0x5555555555555556) [(.mul, 3)]) = 3


/-- `kscan`'s answer, `n` rows read back at `long`, `[]` at an error. -/
private def kreadN (n : USize) (r : Except String (Enc × Option UInt64)) : List UInt64 := match r with
  | .ok (e, _) => (e.raw .i64 n).toList
  | .error _ => []
-- the positions (`Enc.pos`) as both operands of a map: every block is one run on both sides, so `-` and each compare
-- answer one word a block from the metadata (`Col::run`); against a constant a compare settles each block the constant
-- does not cut (`Col::ends`). The row model on four rows, the Rust over three blocks and a part.
example : kwords ((List.range 4).foldlM (kscanRow .ne #[1, 1, 1, 1] #[0, 1, 2, 3] [#[0, 1, 2, 3]]) #[]) = [0, 0, 0, 0] ∧
    kwords ((List.range 4).foldlM (kscanRow .le #[1, 1, 1, 1] #[0, 1, 2, 3] [#[0, 1, 2, 3]]) #[]) = [1, 1, 1, 1] ∧
    kwords ((List.range 4).foldlM (kscanRow .sub #[1, 1, 1, 1] #[0, 1, 2, 3] [#[0, 1, 2, 3]]) #[]) = [0, 0, 0, 0] ∧
    kwords ((List.range 4).foldlM (kscanRow .gt #[1, 1, 1, 1] #[0, 1, 2, 3] [#[2, 2, 2, 2]]) #[]) = [0, 0, 0, 1] := by
  decide
#guard kread (kscan .ne false .i64 .i64 4 none (ks 4 [.pos, .pos])) = [0, 0, 0, 0]
#guard kread (kscan .le false .i64 .i64 4 none (ks 4 [.pos, .pos])) = [1, 1, 1, 1]
#guard kread (kscan .sub false .i64 .i64 4 none (ks 4 [.pos, .pos])) = [0, 0, 0, 0]
#guard kread (kscan .gt false .i64 .i64 4 none (ks 4 [.pos, Coc.encode 8 (Column.packIds 64 4 fun _ => 2)])) = [0, 0, 0, 1]
#guard kreadN 3100 (kscan .ne false .i64 .i64 3100 none (ks 3100 [.pos, .pos])) = List.replicate 3100 0
#guard kreadN 3100 (kscan .ge false .i64 .u1 3100 none (ks 3100 [.pos, .pos])) = List.replicate 3100 1
#guard kreadN 3100 (kscan .sub false .i64 .i64 3100 none (ks 3100 [.pos, .pos]) [(.mul, 3)]) = List.replicate 3100 0
#guard kreadN 3100 (kscan .gt false .i64 .i64 3100 none (ks 3100 [.pos, Coc.encode 8 (Column.packIds 64 3100 fun _ => 1500)])) =
  (List.range 3100).map fun i => if i > 1500 then 1 else 0

/-- An answer's metadata and pack, `([], [])` at an error or a column not `foR`: the bytes `kscan`'s Rust writes. -/
private def kbytes (r : Except String (Enc × Option UInt64)) : List UInt8 × List UInt8 := match r with
  | .ok (.foR m p, _) => (m.toList, p.toList)
  | _ => ([], [])
-- `x * y` of two varying columns is laid out at its envelope's width (`kscanFloor`, `Sink::direct`): rows
-- `x = 1 + i % 10`, `y = 10 - i % 10` multiply to 10 .. 30, 5 bits, while the corners 1·1 .. 10·10 span 7
private def kfx : Enc := Coc.encode 8 (Column.packIds 64 2100 fun i => 1 + i % 10)
private def kfy : Enc := Coc.encode 8 (Column.packIds 64 2100 fun i => 10 - i % 10)
private def kfws : Array UInt64 := (Array.range 2100).map fun i => ((1 + i % 10) * (10 - i % 10)).toUInt64
#guard kscanFloor .mul .i64 2100 none (ks 2100 [kfx, kfy]) [] [] false 1 = #[7, 7, 7]
#guard kbytes (kscan .mul false .i64 .i64 2100 none (ks 2100 [kfx, kfy])) = kbytes (.ok (wordsFoR kfws .empty 1 false
  Int64.minValue #[7, 7, 7], none))
#guard kbytes (kscan .mul true .i64 .f64 2100 none (ks 2100 [kfx, kfy])) = kbytes (.ok (wordsFoR kfws .empty 1 false
  Int64.minValue #[7, 7, 7], none))
-- wider than the rows' own widths, which the same words take without a floor
#guard kbytes (.ok (wordsFoR kfws, none)) ≠ kbytes (.ok (wordsFoR kfws .empty 1 false Int64.minValue #[7, 7, 7], none))
#guard (kreadN 2100 (kscan .mul false .i64 .i64 2100 none (ks 2100 [kfx, kfy]))) = kfws.toList
-- no floor at a boolean answer, a segment-ends answer, or where a corner leaves `i64` (`2^62 · 2`)
#guard kscanFloor .mul .i64 2100 none (ks 2100 [kfx, kfy]) [] [] (false || QAtomicType.u1 == .u1) 1 = #[]
#guard kscanFloor .mul .i64 2100 none (ks 2100 [kfx, kfy]) [] [] true 1 = #[]
#guard kscanFloor .mul .i64 4 none (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun i => 2 ^ 62 + i),
  Coc.encode 8 (Column.packIds 64 4 fun i => i % 3)]) [] [] false 1 = #[]
#guard kbytes (kscan .mul false .i64 .i64 4 none (ks 4 [Coc.encode 8 (Column.packIds 64 4 fun i => 2 ^ 62 + i),
  Coc.encode 8 (Column.packIds 64 4 fun i => i % 3)])) = kbytes (.ok (wordsFoR ((Array.range 4).map fun i =>
  ((2 ^ 62 + i) * (i % 3)).toUInt64), none))

end Rel.Kernel


