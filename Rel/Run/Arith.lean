module

public import Rel.Run.Comp


-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The value verbs and `succ` of the language (`Tm.arith`, `Tm.succ`; their meanings `arithDen`, `succDen` in
`Rel/Lang/Den.lean`) as compositions of the five kernels on encoded columns (PLAN 6.14 W3). Each runs on the rows in
demand `D` and answers `D ≫ ⟦verb⟧`:

- `arithDen k U = (𝟙 ∩ (π₁ ≫ U)(π₁ ≫ U)°) ≫ (𝟙 ∩ (π₂ ≫ U)(π₂ ≫ U)°) ≫ step(k) ≫ U`: the two input tests are
  compositions with `dom U` (`Tab.comp`, `Tab.dom`), `step(k)` one `colMap` of the verb's `Op` and its exactness
  flags (`stepCols`), the kept rows selected by `Tab.keep`, then `≫ U` by `Tab.comp`.
- `succDen U = dom U ≫ (u ↦ u + 1) ≫ dom U`: `Tab.comp` with `dom U` on both sides of one `colMap .add`.

The step reads raw words as `Op.eval` does (two's complement `Int64`); `Ew.intStep`'s null (`Int64.minValue`) is the
word `2^63`. Laws in `Rel/RepTabArith.lean`. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- `Ew.intStep`'s null `Int64.minValue` as a raw word. -/
def nulWord : UInt64 := 0x8000000000000000

/-- **One value verb `k` on the `n` operand rows `a`, `b`**: the answer column `w` and the keep flag (`0`/`1`) of
`stepDen k`: `w` is `Ew.intStep k` of the row, not the null, and for `+ - *` did not wrap. `+ - * div mod` answer the
null at a null operand, `div`/`mod` also at a zero divisor, which is replaced by `1` before `Op.div`/`Op.mod`
(they fail the whole scan at `0`) and the row dropped. A `+`/`-` wrapped where `0 ≤ b` disagrees with `a ≤ w`
(`w ≤ a`); a `*` where `w div a ≠ b` and `a ≠ 0` (`a = 0` replaced by `1` for the divide). `max`/`min` never wrap and
read no null. Any other code is the error naming it. -/
def stepCols (k : UInt8) (n : USize) (x y : Arr .i64 n) : Except String (Arr .i64 n × Enc) := do
  let a := x.enc; let b := y.enc
  let ne (x : Enc) : Except String Enc := colMap .first n x x .i64 .i64 [] [(.ne, nulWord)]
  let isZ (x : Enc) : Except String Enc := colMap .first n x x .i64 .i64 [] [(.eq, 0)]
  let both ← colMap .and n (← ne a) (← ne b)
  if k == Ew.add || k == Ew.sub then
    let w ← colArr (if k == Ew.add then .add else .sub) n a b
    let ord ← if k == Ew.add then colMap .le n a w.enc else colMap .le n w.enc a
    let ex ← colMap .eq n (← colMap .first n b b .i64 .i64 [] [(.le, 0)]) ord
    pure (w, ← colMap .and n (← colMap .and n both (← ne w.enc)) ex)
  else if k == Ew.mul then
    let w ← colArr .mul n a b
    let a0 ← isZ a
    let ex ← colMap .or n (← colMap .eq n (← colMap .div n w.enc (← colMap .or n a a0)) b) a0
    pure (w, ← colMap .and n (← colMap .and n both (← ne w.enc)) ex)
  else if k == Ew.idiv || k == Ew.imod then
    let b0 ← isZ b
    let w ← colArr (if k == Ew.idiv then .div else .mod) n a (← colMap .or n b b0)
    pure (w, ← colMap .and n (← colMap .and n both (← colMap .not n b0 b0)) (← ne w.enc))
  else if k == Ew.greater || k == Ew.lesser then
    let w ← colArr (if k == Ew.greater then .max else .min) n a b (hF := Or.inr (nulFree₂ x.plain y.plain))
    pure (w, ← ne w.enc)
  else throw s!"arith: verb code {k} is none of + - * div mod max min"

/-- The greatest `|u|` over the `n` words `u` of `x`, `none` where one is the word `2^63`: from `colSpan`'s signed
    least and greatest, two `kscan` folds of no chain that the kernel answers from the block headers (`(base, maxv)`),
    no row read; `x` holds no null (`Arr`'s `hasNul` fact), so no flag needs a pass either. -/
def absMax (n : USize) (x : Arr .i64 n) : Except String (Option Nat) := do
  let (lo, hi) ← Tab.colSpan .i64 [] n x.enc
  pure (if lo = nulWord then none else some (max (-lo.toInt64.toInt).toNat hi.toInt64.toInt.toNat))

/-- **The value verb `k` with no row to check** (`+ - *`): where `absMax` bounds the operands, `|a| ≤ A` and `|b| ≤ B`,
    and `A + B` (`*`: `A·B`) is below `2^63`, no row is null or wraps, so `stepCols` would keep every row (`fastCols_spec`):
    one `colArr` of the verb's `Op` answers it. `none` otherwise, at any other verb without reading a column. -/
def fastCols (k : UInt8) (n : USize) (x y : Arr .i64 n) : Except String (Option (Arr .i64 n)) :=
  if k == Ew.add || k == Ew.sub || k == Ew.mul then do
    let some A ← absMax n x | pure none
    let some B ← absMax n y | pure none
    if k == Ew.mul then if A * B < 2 ^ 63 then some <$> colArr .mul n x.enc y.enc else pure none
    else if A + B < 2 ^ 63 then some <$> colArr (if k == Ew.add then .add else .sub) n x.enc y.enc else pure none
  else pure none

/-- `fastCols` at `i64`, `none` at any other atom. -/
def fastAt : (t : QAtomicType) → UInt8 → (n : USize) → Arr t n → Arr t n → Except String (Option (Arr t n))
  | .i64, k, n, x, y => fastCols k n x y
  | _, _, _, _, _ => pure none

/-- The `n` words of `a` read at `t` through `widen t`, as a column: `a` itself where the chain is empty. -/
def wideCol (t : QAtomicType) (n : USize) (a : Enc) : Except String Enc :=
  if widen t = [] then pure a else colMap .first n a a .i64 t (widen t)

/-- The keep flag of a float answer `w`: each word not `nulWord` (`Op.fto`'s NaN), one pass reading `w`'s words. -/
def nanFlag (n : USize) (w : Enc) : Except String Enc := colMap .first n w w .u1 .i64 [] [(.ne, nulWord)]

/-- The answer column of the value verb `k` at the float atom `t` on the `n` operand rows `a`, `b`: one pass of the
    verb's `fverbOne`, the operands through `widen t` and the answer through the verb's chain and `Op.fto t`; a verb
    with no `fverbOne` (`mod`, which reads `x` twice) by `fverbBy` with `colMap` on the widened columns, then
    `Op.fto t`. -/
def fstepArr (t : QAtomicType) (k : UInt8) (n : USize) (x y : Arr t n) : Except String (Arr t n) :=
  match fverbOne k with
  | some (o, c) => colArr o n x.enc y.enc t t (widen t) (c ++ [(.fto t, 0)]) (hF := Or.inr (nulFree₂ x.plain y.plain))
  | none => do
    let r ← fverbBy (fun o x y => colMap o n x y) k (← wideCol t n x.enc) (← wideCol t n y.enc)
    colArr (.fto t) n r r t

/-- **The value verb `k` at the float atom `t`** on the `n` operand rows `a`, `b` (`stepAt`): `fstepArr`, then
    `nanFlag`. -/
def fstepCols (t : QAtomicType) (k : UInt8) (n : USize) (x y : Arr t n) : Except String (Arr t n × Enc) := do
  let w ← fstepArr t k n x y
  pure (w, ← nanFlag n w.enc)

/-- **The float `Op` `o` from the float atom `t` to the atom `u`** on the `n` operand rows `a`, `b` (`floatDen`): one
    pass, each word through `widen t`, `o` (a unary `Op` reads `b` alone) and `Op.ofF64 u`; then `nanFlag`. -/
def fmapCols (t u : QAtomicType) (o : Op) (n : USize) (x y : Arr t n) : Except String (Arr u n × Enc) := do
  let w ← colArr o n x.enc y.enc u t (widen t) [(.ofF64 u, 0)] (hF := Or.inr (nulFree₂ x.plain y.plain))
  pure (w, ← nanFlag n w.enc)

/-- **`max` `min` at an ordered atom `t`** on the `n` operand rows `x`, `y` (`pickAt`): the flag `f` of `x > y` on the
    words widened by their value (`widen t`, `iordAt`), then the picked operand's own stored word `a + (b - a)·f`, so no
    value is re-encoded (the widened word of `t`'s null is `2^63`, no word of `t`); every row kept. -/
def pickCols (t : QAtomicType) (k : UInt8) (n : USize) (x y : Arr t n) : Except String (Arr t n × Enc) := do
  let f ← colMap .gt n x.enc y.enc .i64 t (widen t)
  let a := if k == Ew.greater then y.enc else x.enc
  let b := if k == Ew.greater then x.enc else y.enc
  pure (← colArr .add n (← colMap .mul n (← colMap .sub n b a) f) a t, ← colMap .eq n f f .u1)

/-- The value verb `k` at the atom `t`: `stepCols` at `i64`, `fstepCols` at a float atom, `pickCols` for `max` `min`
    at any other atom with an order, the error naming any other (`stepAt` has no row there). -/
def stepColsAt : (t : QAtomicType) → UInt8 → (n : USize) → Arr t n → Arr t n → Except String (Arr t n × Enc)
  | .i64, k, n, a, b => stepCols k n a b
  | .f32, k, n, a, b => fstepCols .f32 k n a b
  | .f64, k, n, a, b => fstepCols .f64 k n a b
  | t, k, n, a, b => if t.ordNum.isSome && (k == Ew.greater || k == Ew.lesser) then pickCols t k n a b
    else throw s!"arith on objects of {repr t}: no value verb"

namespace Tab
variable {K : Obj}

/-- Each word `u` of the `i64` column `e` to `u + [u ≠ null]` (`Ew.intStep`'s wrapping `u + 1`, the null to itself) by
    two `colMap`s: the step of `succOp`. -/
def succCol (n : USize) (e : Enc) : Except String (Arr .i64 n) := do
  colArr .add n e (← colMap .first n e e .i64 .i64 [] [(.ne, nulWord)])

end Tab

/-- The value verbs, each a row of `prims` under its q name with its `Ew` code (`Tab.arithOp`), on pairs of one
    number atom and no universe (§3.5); `max` `min` are the fused rows of their definition `τ(≤)π₂ ∪ τ(>)π₁` at a
    value atom. -/
def arithOps : List (String × UInt8) :=
  [("plus", Kernel.Ew.add), ("minus", Kernel.Ew.sub), ("times", Kernel.Ew.mul), ("div", Kernel.Ew.idiv),
   ("mod", Kernel.Ew.imod), ("divide", Kernel.Ew.divide), ("max", Kernel.Ew.greater), ("min", Kernel.Ew.lesser)]

/-- The orders as tests on pairs, each a row of `prims` (`Tab.cmpOp`): `lt` is `<` (`ordOp true`), `le` is `≤`. `le`
    is a row, not `lt ∪ 𝟙`: at a float atom `-0.0 ≤ +0.0` holds, `-0.0 < +0.0` does not (`Rel.Lang.AtomOrderTest`). -/
def cmpOps : List (String × Bool) := [("lt", true), ("le", false)]

/-- The surface symbol of the order, strict or not: the row of an order's universe (`cmpRelRow`) is named by it, the
    test row (`cmpRow`) by its `cmpOps` key. -/
def ordSym (strict : Bool) : String := if strict then "<" else "≤"

/-- **The value verbs at `1+i64`**: the verb's kernel `Op` `o`, how the operands' null flags combine `b`, and the word
    a null operand reads `f`. `max`/`min`: `kscan` orders null (`Op.nulFold o = some (b, f)`); `+ - *` propagate it
    (`b = or`), `f` the null `stepCols` reads. `div`/`mod`/`divide` have none: a zero divisor drops a non-null row.
    The rule `arithOp` runs on `1+i64` reads this, not the verbs' names. -/
def nulVerb (k : UInt8) : Option (Op × Op × UInt64) :=
  match (if k == Ew.greater then some Op.max else if k == Ew.lesser then some Op.min else none) with
  | some o => o.nulFold.map fun (b, f) => (o, b, f)
  | none => ([(Ew.add, Op.add), (Ew.sub, .sub), (Ew.mul, .mul)].lookup k).map fun o => (o, .or, nulWord)

namespace Tab

/-- The error `msg x i` at the first row of `X` flagged `1` in `f` (row `i` of the flagged rows `x`; `Tab.keep` keeps
    row order), none if no row is. `msg` reads that one row by kernel (`Arr.read`), no column decoded. -/
def failAt {A : Obj} {n : USize} (X : Vals A n) (f : Enc) (msg : {m : USize} → Vals A m → Fin m.toNat → String) :
    Except String Unit := do
  let T ← Tab.keep (k := A) (v := A) ⟨n, X, X⟩ f
  if h : 0 < T.n.toNat then throw (msg T.key ⟨0, h⟩) else pure ()

/-- **An `i64` value verb never wraps** (owner decision): a row `stepCols` drops with both operands non-null and a
    divisor `≠ 0` is a `+ - *` whose answer left `i64` (or is the null word), and the run fails naming the row, the
    operands and the type; a null operand and a zero divisor still have no image. A float atom has no check (`±∞`). -/
def arithOvf (s : String) {t t' : QAtomicType} {n : USize} (X : Vals (.prod (.atom t) (.atom t')) n) (keep : Enc) :
    Except String Unit :=
  match t, t', X with
  | .i64, .i64, X => do
    let nn (x : Enc) := colMap .first n x x .i64 .i64 [] [(.ne, nulWord)]
    let z ← colMap .first n X.2.enc X.2.enc .i64 .i64 [] [(.eq, 0)]
    let f ← colMap .and n (← colMap .and n (← nn X.1.enc) (← nn X.2.enc))
      (← colMap .and n (← colMap .not n keep keep) (← colMap .not n z z))
    failAt (A := .prod .long .long) X f fun x i =>
      match Arr.read (t := .i64) x.1 i, Arr.read (t := .i64) x.2 i with
      | .ok a, .ok b => s!"{s}: i64 overflow at {s}({a.toInt}, {b.toInt})"
      | .error e, _ | _, .error e => s!"{s}: i64 overflow, and reading its row failed: {e}"
  | _, _, _ => pure ()

/-- The `n` words of the `1+t` column `x` as a plain column, a null row's word the fill: `max` against the constant fill
    (`kscan .null` for the row count), a null reading `max`'s identity `nulWord`, the flags' `and` `0`
    (`kscan_and_plain`: the constant holds no null). The fill is `nulWord`, the least `i64`, at an 8-byte `t`, and `0`
    at a narrower one, whose raw words are zero-extended, so `max` keeps every value. -/
def fillNulCol {t : QAtomicType} (n : USize) (x : Opt t n) : Except String (Arr t n) :=
  match hz : kscan .null false t t n none [(n, x.enc)] [] [(.first, if t.width = some 8 then nulWord else 0)] with
  | .error m => .error m
  | .ok z =>
    match h : kscan .max false t t n none [(n, x.enc), (n, z.1)] with
    | .error m => .error m
    | .ok r =>
      have hc := kscan_closed (fun h => by cases h) (.inl rfl) hz
      have hs : t.width.isSome := by
        have hx := x.wf; unfold Enc.WF at hx; split at hx <;> first | exact hx.1 | rfl | exact hx.elim
      .ok (Arr.mk r.1 (kscan_wf h).2 (kscan_and_plain rfl (Option.some_get hs).symm hs rfl
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl) <;> first | exact x.wf | exact hc.2.1)
        ⟨(n, z.1), List.mem_cons_of_mem _ List.mem_cons_self, rfl, hc.2.2⟩ h))

/-- **A verb `k` that propagates null** (`nulVerb`'s `b = or`: `+ - *`) on the `1+i64` columns `x`, `y`: the carrier
    `p` (`min` of the two, flags `or`, each word to `i64` max by the post chain), `stepCols` and `arithOvf` on the
    operands filled with `nulWord` (`fillNulCol`), its answer `nulWord` where it kept no row (an operand's value is the
    word `2^63`, as `Ew.intStep` answers), and the answer `min` of that and `p`: `p`'s null, else the step. -/
def nulStepCol (s : String) (k : UInt8) (n : USize) (x y : Opt .i64 n) : Except String (Opt .i64 n) := do
  let p ← kscan .min false .i64 .i64 n none [(n, x.enc), (n, y.enc)] [] [(.first, 0x7fffffffffffffff)]
  let x' ← fillNulCol n x; let y' ← fillNulCol n y
  let (w, keep) ← stepCols k n x' y'
  arithOvf s (t := .i64) (t' := .i64) (x', y') keep
  -- a non-null `1+i64` can hold the word `2^63`, which `Ew.intStep` answers as null: so `d` selects `nulWord` by
  -- `keep`, `nulWord - (nulWord - w)·keep`, not by the operands' flags

  let d ← colMap .mul n (← colMap .first n w.enc w.enc .i64 .i64 [] [(.sub, nulWord)]) keep .i64 .i64 []
    [(.sub, nulWord)]
  scanOpt .min false .i64 .i64 n none [(n, d), (n, p.1)]

/-- **The row `s` of `arithOps` after the keys of `T`** (`GenK.after`'s form, `rowDens`: `stepOn`): `stepColsAt` of
    the two components of `T`'s values (`fastAt` where no row can be dropped), the rows it keeps with their answers keyed as in `T` (`Tab.keep`, no `canon`),
    the run failing where an `i64` answer overflowed (`arithOvf`). So `r ≫ s` maps `r`'s rows as they are, duplicates
    kept (owner decision R). The row is the first argument so `kernRows` names one constant for every name. -/
def arithMap (s : String) {K A B : Obj} (T : Tab K A) : Except String (Tab K B) :=
  match arithOps.lookup s, A, B, T with
  | some k, .prod (.atom t) (.atom t'), .atom u, ⟨n, Y, X⟩ =>
    if h : t = u ∧ t' = u then do
      -- operand bounds that rule out every null and wrap answer each row unchecked: no flags, `arithOvf` or `keep`
      match ← fastAt u k n (h.1 ▸ (X.1 : Arr t n)) (h.2 ▸ (X.2 : Arr t' n)) with
      | some w => pure ⟨n, Y, w⟩
      | none =>
        let (w, b) ← stepColsAt u k n (h.1 ▸ (X.1 : Arr t n)) (h.2 ▸ (X.2 : Arr t' n))
        arithOvf s X b
        Tab.keep (k := K) (v := .atom u) ⟨n, Y, w⟩ b
    else .error s!"{s} runs from a pair of one number object to it, found {repr t}×{repr t'} to {repr u}"
  | some k, .prod (.opt (.atom .i64)) (.opt (.atom .i64)), .opt (.atom .i64), ⟨n, Y, X⟩ =>
    match nulVerb k with
    | some (o, b, f) => do
      let x : Opt .i64 n := X.1; let y : Opt .i64 n := X.2
      -- an op `kscan` orders null by reads the columns itself; any other propagates null (`nulStepCol`)
      let r ← if o.nulFold = some (b, f) then scanOpt o false .i64 .i64 n none [(n, x.enc), (n, y.enc)]
        else nulStepCol s k n x y
      pure ⟨n, Y, r⟩
    | none => .error s!"{s} on 1+i64: a zero divisor drops a non-null row, which a `1+i64` answer cannot"
  | some _, _, _, _ => .error s!"{s} runs from a pair of one number object to it"
  | none, _, _, _ => .error s!"{s}: no value verb"

/-- **The row `s` of `arithOps` on the pairs `X`**: `arithMap` keyed by `X` itself. -/
def arithOp (s : String) {A B : Obj} {n : USize} (X : Vals A n) : Except String (Tab A B) := arithMap s (K := A) ⟨n, X, X⟩

/-- **The row `succ` after the keys of `T`** (`rowDens`: `succOn`): `succCol` of `T`'s values keyed as in `T`,
    `Tab.succ`'s step without its universe; the run fails at `Int64.maxValue`, whose `u + 1` would wrap to the null
    (owner decision, as `arithOvf`). -/
def succMap {K A B : Obj} (T : Tab K A) : Except String (Tab K B) :=
  match A, B, T with
  | .atom .i64, .atom .i64, ⟨n, Y, X⟩ => do
    let s ← succCol n (Arr.enc X)
    failAt (A := .long) X (← colMap .first n (Arr.enc X) (Arr.enc X) .i64 .i64 [] [(.eq, 0x7FFFFFFFFFFFFFFF)])
      fun x i => match Arr.read (t := .i64) x i with
        | .ok u => s!"succ: i64 overflow at succ({u.toInt})"
        | .error e => s!"succ: i64 overflow, and reading its row failed: {e}"
    pure ⟨n, Y, s⟩
  | _, _, _ => .error "succ runs from an object of i64 to it"

/-- **The row `succ` on the values `X`**: `succMap` keyed by `X` itself. -/
def succOp {A B : Obj} {n : USize} (X : Vals A n) : Except String (Tab A B) := succMap (K := A) ⟨n, X, X⟩

/-- **The row `mix` after the keys of `T`** (`rowDens`: `mixOn`): one `kscan` map of `Op.mix`, each word to
    splitmix64 at that counter (`Op.mixWord`), keyed as in `T`; every value has an image, so nothing is dropped. -/
def mixMap {K A B : Obj} (T : Tab K A) : Except String (Tab K B) :=
  match A, B, T with
  | .atom .i64, .atom .i64, ⟨n, Y, X⟩ => do
    let s ← colArr .mix n (Arr.enc X) (Arr.enc X)
    pure ⟨n, Y, s⟩
  | _, _, _ => .error "mix runs from an object of i64 to it"

/-- **The row `mix` on the values `X`**: `mixMap` keyed by `X` itself. -/
def mixOp {A B : Obj} {n : USize} (X : Vals A n) : Except String (Tab A B) := mixMap (K := A) ⟨n, X, X⟩

end Tab

/-! ### Checks: an `i64` overflow fails the run naming the row; a null operand and a zero divisor do not -/

private def ovBig : Arr .i64 3 := Arr.ofBytes .i64 (packLongs [1, 9223372036854775807, 5]) (by longs_lit)
private def ovOne : Arr .i64 3 := Arr.ofBytes .i64 (packLongs [1, 1, 1]) (by longs_lit)
private def ovTwo : Arr .i64 3 := Arr.ofBytes .i64 (packLongs [4, 2, 0]) (by longs_lit)
private def err {A B : Obj} (e : Except String (Tab A B)) : String := match e with | .error m => m | .ok _ => ""

#guard err (Tab.arithOp "plus" (A := .prod .long .long) (B := .long) (n := 3) (ovBig, ovOne)) ==
  "plus: i64 overflow at plus(9223372036854775807, 1)"
#guard err (Tab.arithOp "times" (A := .prod .long .long) (B := .long) (n := 3) (ovBig, ovTwo)) ==
  "times: i64 overflow at times(9223372036854775807, 2)"
#guard err (Tab.arithOp "minus" (A := .prod .long .long) (B := .long) (n := 3) (ovOne, ovBig)) == ""
#guard (Tab.arithOp "plus" (A := .prod .long .long) (B := .long) (n := 3) (ovOne, ovTwo)).toOption.map Tab.toList ==
  some [((1, 4), 5), ((1, 2), 3), ((1, 0), 1)]
#guard (Tab.arithOp "div" (A := .prod .long .long) (B := .long) (n := 3) (ovBig, ovTwo)).toOption.map Tab.toList ==
  some [((1, 4), 0), ((9223372036854775807, 2), 4611686018427387903)]
#guard err (Tab.succOp (A := .long) (B := .long) (n := 3) ovBig) ==
  "succ: i64 overflow at succ(9223372036854775807)"
#guard (Tab.succOp (A := .long) (B := .long) (n := 3) ovTwo).toOption.map Tab.toList == some [(4, 5), (2, 3), (0, 1)]

end Rel
