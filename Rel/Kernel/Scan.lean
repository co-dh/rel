module

public import Rel.Kernel.Coc
public import Rel.Kernel.Op
public import Rel.Kernel.Scatter

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Kernel.Scan` the Rel kernels reach; `Rel.Kernel.Scan` imports it. -/


namespace Rel.Kernel.Scan


/-- The element layouts of a dense payload, in the order `crate/src/key.rs`'s `SK_*` names them. A layout, not a
q type: `int`, `date` and `minute` are one entry here because they are one loop. `c8` stands beside `u8`: both read
one unsigned byte, and `char`'s null is the blank where `byte` has none. -/
inductive Kind | bit | u8 | i16 | i32 | i64 | f32 | f64 | c8 | i8 | u64
  deriving DecidableEq, Repr, Inhabited

namespace Kind

/-- Bytes one element occupies in a dense payload; `bit` answers 1. -/
def width : Kind → Nat
  | .bit | .u8 | .c8 | .i8 => 1
  | .i16 => 2
  | .i32 | .f32 => 4
  | .i64 | .f64 | .u64 => 8

end Kind
end Rel.Kernel.Scan

namespace Rel.Kernel

open Rel.Kernel.Scan

/-- `e`'s `n` raw words at `t`, or how many it holds instead: `Enc.raw` answers none at a type the form does not hold
(a `syms` or `gen` column, a `bits` one read at a non-boolean type, an `alp` one at a boolean), and `kscan` reads every column at all `n` rows. -/
def rawAll (t : QAtomicType) (n : USize) (e : Enc) : Except String (Array UInt64) :=
  if (e.raw t n).size = n.toNat then .ok (e.raw t n)
  else .error s!"kscan: a column holds {(e.raw t n).size} raw elements, not {n.toNat}"

/-- Row `i` of `kscan` after the rows before it, `out`: the carry is the previous row's answer, or the seed's row `i`
where `seg` starts a segment (and at row 0); `op` then folds every other column's row `i` into it, left to right. -/
def kscanRow (op : Op) (seg seed : Array UInt64) (xs : List (Array UInt64)) (out : Array UInt64) (i : Nat) :
    Except String (Array UInt64) :=
  -- every array holds `n` words (`rawAll`) and `i < n`, so no `getD` here answers its default
  out.push <$> xs.foldlM (fun a x => op.eval a (x[i]?.getD 0))
    (if 0 < i ∧ seg[i]?.getD 0 = 0 then out[i - 1]?.getD 0 else seed[i]?.getD 0)

/-- A word through the per-row chain `c` of `kscan`: each step `(o, k)` maps the word `x` to `o.eval k x`, left to
right — a unary `Op` reads `x` alone, a binary one meets the constant `k` on its left (`(.ne, w)`: is `x` not `w`). -/
def chain (c : List (Op × UInt64)) (x : UInt64) : Except String UInt64 := c.foldlM (fun x p => p.1.eval p.2 x) x

/-- Every word of `a` through `chain c`. -/
def chainAll (c : List (Op × UInt64)) (a : Array UInt64) : Except String (Array UInt64) :=
  List.toArray <$> a.toList.mapM (chain c)

/-- The segment marks of `kscan`'s `n` rows: `seg` read as booleans, or every row a segment at `none` (a map, which
then reads no column for it). -/
def segAll (n : USize) : Option Enc → Except String (Array UInt64)
  | none => .ok (Array.replicate n.toNat 1)
  | some e => rawAll .u1 n e

/-- Whether `kscan` reads its sources as **one stream**: `first` over several sources and no chain. The answer is then
the sources one after the other (`n` the sum of their row counts), the seed being that stream and no column folded
into it; any other call folds its sources row by row, each holding `n` rows. -/
def kscanStream (op : Op) (es : List (USize × Enc)) (pre post : List (Op × UInt64)) : Bool :=
  (match op with | .first => true | _ => false) && pre.isEmpty && post.isEmpty && decide (1 < es.length)

/-- Whether `kscan` refuses before reading a word: only where a row exists, a chain step that can fail
(`Op.stepFails`), or a folded column under an op reading its divisor from the carry (`Op.readsDivisor`). -/
def kscanRefuses (op : Op) (n : USize) (es : List (USize × Enc)) (pre post : List (Op × UInt64)) : Bool :=
  n != 0 && (op.readsDivisor && 1 < es.length || (pre ++ post).any fun p => p.1.stepFails p.2)

/-- The word that stands for a null row of a call's sources: `Op.nulFold`'s identity, for an op with one, and only where
some source holds a null (`hasNul`); `none` otherwise, the call then refusing a null row as every other op does. -/
def nulFillOf (op : Op) (es : List (USize × Enc)) : Option UInt64 :=
  (op.nulFold.map (·.2)).filter fun _ => es.any fun p => hasNul p.2

/-- The words `w` with `k` at each row whose flag `fl` is set. -/
def fillNul (k : UInt64) (fl w : Array UInt64) : Array UInt64 :=
  Array.ofFn fun i : Fin w.size => if fl[i.1]?.getD 0 != 0 then k else w[i]

/-- The columns `kscan` folds, each source's `nⱼ` words through `chain pre`, and the null flags: one array of the sources'
joined flags for a stream, the flags of every column where `nulFillOf` has a word (a null row's word is then that word),
none else. A stream is one column, the sources joined, and their `nⱼ` must sum to `n`.
Otherwise every source holds `n` rows and none a null (`noNul`): no op but a stream's `first` has an answer at one, except
`null`, whose seed is the first source's flags (the answer holds none), and `min`/`max` (`Op.nulFold`). -/
def kscanCols (op : Op) (s : QAtomicType) (n : USize) (es : List (USize × Enc)) (pre post : List (Op × UInt64)) :
    Except String (List (Array UInt64) × List (Array UInt64)) := do
  let ws ← es.mapM fun p => rawAll s p.1 p.2 >>= chainAll pre
  if kscanStream op es pre post then
    if (es.map (·.1.toNat)).sum != n.toNat then throw s!"kscan: the sources do not hold n = {n} rows in all"
    pure ([ws.foldl (· ++ ·) #[]], [es.foldl (fun a p => a ++ foRNuls p.1 p.2) #[]])
  else
    if es.any (·.1 != n) then throw s!"kscan: a source holds a row count other than n = {n}"
    match nulFillOf op es with
    | some k => pure ((es.zip ws).map fun q => fillNul k (foRNuls q.1.1 q.1.2) q.2, es.map fun p => foRNuls p.1 p.2)
    | none =>
      -- `null` reads the first source's flags as its words; every other column, and every other op, refuses a null row
      let fl := if op = .null then es.take 1 else []
      (es.drop fl.length).forM fun p => noNul "kscan" p.1 p.2
      pure (fl.map (fun p => foRNuls p.1 p.2) ++ ws.drop fl.length, [])

/-- The rows of `a` that end a segment of the marks `g`: the last row, and each row before one that starts a segment. -/
noncomputable def endRows (g a : Array UInt64) : Array UInt64 :=
  ((List.range a.size).filter fun i => i + 1 = a.size ∨ g[i + 1]?.getD 0 ≠ 0).toArray.map fun i => a[i]?.getD 0

/-- The factor `c` of a step that is `x ↦ c·x + d` on every word: `x ↦ o.eval k x` (`acc = false`) or
`a ↦ o.eval a k` (`acc = true`); none where the step is not affine with a factor known from `k` alone. -/
def Op.factor : Op → Bool → UInt64 → Option Int
  | .add, _, _ | .sub, true, _ | .first, true, _ | .last, false, _ => some 1
  | .sub, false, _ | .neg, false, _ => some (-1)
  | .mul, _, k => some k.toInt64.toInt
  | _, _, _ => none

/-- **The answer's step** (`doc/for-step-decode`, owner decision N): a map `x ↦ c·x + d` of one source at step `s`,
`c ≥ 1`, answers at step `c·s`, so its residuals are the source's and only the metadata moves. The source is operand 0
where operand 1 is one word (after `pre`), else operand 1 where operand 0 is; `c` is the product of `Op.factor` over
`pre`, the op and `post`. The step holds only where every word of a `2 ^ lgEnc`-row block is the block's first plus a
multiple of it (what `Coc.encode` reads back whole), no row is null and the answer is no boolean; 1 elsewhere. -/
noncomputable def kscanStep (op : Op) (t : QAtomicType) (seg : Option Enc) (es : List (USize × Enc)) (pre post : List (Op × UInt64))
    (cols : List (Array UInt64)) (ws : Array UInt64) : UInt64 :=
  let chainF := fun c : List (Op × UInt64) => c.foldlM (fun a p => (a * ·) <$> p.1.factor false p.2) (1 : Int)
  let one := fun a : Array UInt64 => a.all (· == a[0]?.getD 0)
  let src : Option (Nat × Int) := match cols with
    | [_] => some (0, 1)
    | [a, b] => if one b then (0, ·) <$> op.factor true (b[0]?.getD 0)
      else if one a then (1, ·) <$> op.factor false (a[0]?.getD 0) else none
    | _ => none
  let stepOf := fun e : Enc => match e with | .foR md _ => (Column.stepAt md).toNat | _ => 1
  let B := 2 ^ Column.lgEnc
  let dc := fun S : Int => (List.range ws.size).all fun j =>
    ((Coc.rank (Coc.ordBot t.unsigned) (ws[j]?.getD 0).toInt64 : Int) -
      Coc.rank (Coc.ordBot t.unsigned) (ws[j / B * B]?.getD 0).toInt64) % S == 0
  match src, chainF pre, chainF post with
  | some (i, f), some p, some q =>
    let c := p * f * q
    let S := c * stepOf ((es[i]?.map (·.2)).getD (.foR .empty .empty))
    if seg.isNone && !kscanStream op es pre post && (nulFillOf op es).isNone && t != .u1 && 1 ≤ c && 2 ≤ S &&
      S < 2 ^ 63 && dc S then S.toNat.toUInt64 else 1
  | _, _, _ => 1

/-- The least width of each answer block of a map `x * y` of two `i64` `foR` columns, every row a segment, no chain
(`Producer::bound`): the width of the product's envelope, the least to the greatest of the four products of the
operands' block ends (`baseAt` and the `maxv` after the bases), so the writer lays the answer out before its rows are
computed (`Sink::direct`, no staging copy). Base and maximum stay the rows' own. Empty, every block at its rows' width,
where a block is not a `lgEnc` block without null, a corner product leaves `i64`, the step is not 1, or `skip`: the
answer is boolean or only segment ends. -/
def kscanFloor (op : Op) (s : QAtomicType) (n : USize) (seg : Option Enc) (es : List (USize × Enc))
    (pre post : List (Op × UInt64)) (skip : Bool) (S : UInt64) : Array Nat :=
  match op, s, seg, es, pre, post with
  | .mul, .i64, none, [(_, .foR m₁ _), (_, .foR m₂ _)], [], [] =>
    if skip || S != 1 then #[] else
    let B := 2 ^ Column.lgEnc
    let lim := fun (m : ByteArray) (b : Nat) =>
      ((Column.baseAt m b).toInt64.toInt, (Column.bitsAt m (8 * Column.nblk m + 8 * b) 8).toInt64.toInt)
    let ok := fun (m : ByteArray) (b : Nat) => Column.lgAt m == Column.lgEnc && decide (b < Column.nblk m) && !Column.nulAt m b
    let env := fun b =>
      let ((a, c), (d, e)) := (lim m₁ b, lim m₂ b)
      let k := [a * d, a * e, c * d, c * e]
      if ok m₁ b && ok m₂ b && k.all (fun v => decide (-2 ^ 63 ≤ v ∧ v < 2 ^ 63)) then
        some (Column.widthFor (k.foldl max (a * d) - k.foldl min (a * d)).toNat) else none
    ((Array.range ((n.toNat + B - 1) / B)).mapM env).getD #[]
  | _, _, _, _, _, _ => #[]

/-- **The scan primitive** (design §4, `raw_kscan`): the segmented prefix fold of `op` over the `n` rows of `es`, read
at `s`. Each source is a count `nⱼ` of rows and a column (`kscanCols`: all `n` but in a stream). `seg`, read as booleans, marks the rows that start a segment (`none`: every row does); the first column of
`es` is the seed a segment starts from and the others are folded into each row. So a map is every row a segment
(`out[i] = op(a[i], b[i])`), a scan one segment from a seed column, a fold a scan's last row, and `es = [e]` fills `e`
forward from the marked rows. A stream (`kscanStream`) is the one scan of the sources in order, the concatenation of
the columns: a null row of a source is a null row of the answer, its flag carried as `seg` carries the word. `min`/`max`
(`Op.nulFold`) read a null row as the identity of their order (`nulFillOf`) and flag the answer's row as `min`/`max` of
nulls: `max(0N,5) = 5`, `min(0N,5) = 0N`, `max(0N,0N) = 0N`. Every other call refuses a null source row.
**Owner approval A, 2026-11-20: per-row Op chain.** Each word read from `es` first goes through `chain pre` and each
answer word through `chain post`; the fold's carry is the answer before `post`. So an element-wise computation of several
`Op`s — widen on load, the verb, `fto`, a compare against a constant — is one pass writing one encoded column, never an
intermediate column per `Op`. `kscanRefuses` is checked up front, so a chain never fails part way through and an op
reading its divisor from the carry, which no up-front test sees, never runs.
With `rev` it is the same scan run from the last row back (van Herk's backward pass): the forward scan of every column
reversed, `seg` included, then reversed, so `seg` marks the row a segment starts at walking backwards (its last row in
forward order) and the last row always starts one.
The answer is `foR` at every `t`, the words encoded whole by `Coc.encode` at 8 bytes and read back by `Enc.raw` cut to
`t`'s width; at a boolean `t` each word is cut to its low bit first, a `foR` of `u1` being what `Enc.WF` admits there.
Beside the answer it returns the **fold result**: the word of the row the fold visits last (row `n − 1`, row 0 under
`rev`), cut to `t`'s width as `Enc.raw t` reads it back (`kscan_last`), and `none` at `n = 0`, where no row is visited.
With `ends` the answer holds only each segment's last row (in fold order, `endRows`): one row for one segment, the
segments' fold values for `seg`; the fold result is the same.
With `noMin` the answer is nullable: a row of it not null holding the word 2^63 is the `.error` (`wordsOpt`).
An `Op.eval` error, a column short of its `nⱼ` raw words, an empty `es` or a `t` of no width is the `.error`, never a default. -/
@[extern "qlean_k_scan"]
def kscan (op : @& Op) (rev : Bool) (s t : QAtomicType) (n : USize) (seg : @& Option Enc) (es : @& List (USize × Enc))
    (pre post : @& List (Op × UInt64) := []) (ends : Bool := false) (noMin : Bool := false) :
    Except String (Enc × Option UInt64) := do
  if kscanRefuses op n es pre post then
    throw "kscan: the op is rdiv or rmod, or a chain step fails at some word (div, mod, or rdiv/rmod by 0)"
  let rv := fun a : Array UInt64 => if rev then a.reverse else a
  let g ← segAll n seg
  -- `ends`: only the last row of each segment, in fold order (`kscan_ends`); the fold result is still the last row
  let keep := fun a : Array UInt64 => if ends then endRows (rv g) a else a
  match ← kscanCols op s n es pre post with
  | ([], _) => .error "kscan: es is empty; its first column is the seed"
  | (seed :: xs, ns) =>
    let out ← chainAll post (← (List.range n.toNat).foldlM (kscanRow op (rv g) (rv seed) (xs.map rv)) #[])
    match t.width with
    | none => .error "kscan: the answer type has no fixed width"
    | some w =>
      let ws := (rv (keep out)).map fun v => if t = .u1 then v % 2 else v
      let S := kscanStep op t seg es pre post (seed :: xs) ws
      -- the flags go through the fold as the seed's words do, a carried row keeping its flag
      -- and fold as the op orders null (`Op.nulFold`: `and`/`or`), `first` where the op has no order
      let nl ← (List.range n.toNat).foldlM (kscanRow (op.nulFold.elim .first (·.1)) (rv g) (rv (ns.headD #[]))
        ((ns.drop 1).map rv)) #[]
      let nul := if ns.any (·.any (· != 0)) then nulMap (rv (keep nl)) else .empty
      -- `out` is in fold order, so its last word is the row visited last
      let fin := out.back?.map fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))
      -- a flag, as a nullable answer with no null has the empty `nul` of one that is not nullable
      match noMin with
      | false => pure (wordsFoR ws nul S t.unsigned t.forbidden (kscanFloor op s n seg es pre post (ends || t == .u1) S), fin)
      | true => (·, fin) <$> wordsOpt "kscan" ws nul S t.unsigned t.forbidden (kscanFloor op s n seg es pre post (ends || t == .u1) S)

end Rel.Kernel
