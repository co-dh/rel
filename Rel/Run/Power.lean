module

 public import Rel.Run.Div

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The power operators `est`, `front` of `Tm` (`Rel/Run/Lang/Tm.lean`) and the `prims` rows `τ`, `length`,
`setify`, `at` (`rowDens`) as operators on `Tab` over the five kernels (PLAN 6.14 W3, step T5), on the encoded columns as
they are, as `Rel/Run/Div.lean`. Each is run on the values in demand `X` its context gives, as the old `Gen.*` and
`RowCode.*` bodies read them, and its right-hand side is its denotation (`Rel/Lang/Den.lean`: `estDen`, `frontDen`,
`atOnDen`, `rowDens`). `est` and `front` read their order as a test `q` of pairs, run only on the pairs one array holds
(`Gen.est`, `Gen.front`); `τ` and `setify` are `Λ` of `𝟙` and of `∋`; `length` and `at` read the cell bounds. -/

namespace Rel
open  Rel.Kernel Rel.Verify

namespace Tab
variable {A B : Obj}

/-- **`τ` on `X`** (`rowDens`: `Y = [a]`): `Λ(𝟙)`, each value to the cell holding it alone (`lam` of `idU`). -/
def tau {n : USize} (X : Vals A n) : Except String (Tab A (.arr A)) := do lam X (← idU X)

/-- **`setify` on the arrays `X`** (`rowDens`: `Λ(∋)`): each array to the set of its elements, stored as its array,
ascending and each once (`Λ` of `mem`, a `canon` answer: `lamOf`), read at `P(B)` (`ValsB`'s `.set` row is the `.arr`
one). -/
def setify {n : USize} (X : Vals (.arr B) n) : Except String (Tab (.arr B) (.set B)) := do
  match ← lamOf X (← mem X) with
  | ⟨n, k, ⟨m, lo, hi, f⟩⟩ => pure ⟨n, k, ⟨m, lo, hi, f⟩⟩

/-- **`elems` on the sets `X`** (`rowDens`: `elemsDen`): each set to its ascending array. A set is stored as that
array (`ValsB`'s `.set` row is the `.arr` one), so the value side is `X`'s own columns read at `[B]`: no kernel. -/
def elems {n : USize} (X : Vals (.set B) n) : Except String (Tab (.set B) (.arr B)) :=
  match X with
  | ⟨m, lo, hi, f⟩ => pure ⟨n, ⟨m, lo, hi, f⟩, ⟨m, lo, hi, f⟩⟩

/-- The same cell serves as the non-empty key and the array value. -/
def nonEmptyToList {n : USize} (X : Vals (.nonEmpty B) n) : Except String (Tab (.nonEmpty B) (.arr B)) :=
  match X with
  | ⟨m, lo, hi, f⟩ => pure ⟨n, ⟨m, lo, hi, f⟩, ⟨m, lo, hi, f⟩⟩

/-- **`bagify` on the arrays `X`** (`rowDens`: `bagifyDen`): each array to the bag of its elements, stored ascending
by key (decision Z): `Λ` of `memAt`, whose members `(xs[u], u)` are distinct, so `lamOf` sorts each cell by key and
offset and drops no member; the offset column is then dropped. The sort is `setify`'s, with the offset in place of
the dedup. -/
def bagify {n : USize} (X : Vals (.arr B) n) : Except String (Tab (.arr B) (.bag B)) := do
  match ← lamOf X (← Tab.canon (← memAt X)) with
  | ⟨n, k, ⟨m, lo, hi, f⟩⟩ => pure ⟨n, k, ⟨m, lo, hi, f.1⟩⟩

/-- Keep the cells with `lo < hi`, then read their columns at the non-empty object. -/
def toNonEmpty {n : USize} (X : Vals (.arr B) n) : Except String (Tab (.arr B) (.nonEmpty B)) :=
  match X with
  | ⟨m, lo, hi, f⟩ => do
    if 2 ^ 63 ≤ m.toNat then throw s!"toNonEmpty: a payload of {m} rows, past 2^63"
    let (k, sel) ← whereCol n (← colMap .lt n lo.enc hi.enc)
    let ⟨m', lo', hi', f'⟩ ← ValsB.gather (A := .arr B) k sel ⟨m, lo, hi, f⟩
    pure ⟨k, ⟨m', lo', hi', f'⟩, ⟨m', lo', hi', f'⟩⟩

/-- **`length` on the arrays `X`** (`rowDens`: `w = xs.length`), the fused form of the fold: each cell to its width
`hi - lo` (a `colMap .sub`); no `canon`. A payload of `2^63` rows or more, whose width an `Int64` cannot hold, is
the error. -/
def length {n : USize} (X : Vals (.arr B) n) : Except String (Tab (.arr B) .long) :=
  match X with
  | ⟨m, lo, hi, f⟩ => do
    if 2 ^ 63 ≤ m.toNat then throw s!"length: a payload of {m} rows, past an Int64 count"
    pure ⟨n, ⟨m, lo, hi, f⟩, ← colArr .sub n hi.enc lo.enc⟩

/-- **`at` on the pairs `X = (xs, k)`** (`atOnDen`), positions from `0`: the rows whose
index is nonneg and below the cell's width (`colMap .and` of `k < hi - lo` and `0 ≤ k`, `whereCol`), each to the
payload at `lo + k` (`kgather` there); no `canon`. -/
def atIx {n : USize} (X : Vals (.prod (.arr B) .long) n) : Except String (Tab (.prod (.arr B) .long) B) :=
  match X with
  | (⟨m, lo, hi, f⟩, k) => do
    if 2 ^ 63 ≤ m.toNat then throw s!"at: a payload of {m} rows, past 2^63"
    let w ← colMap .sub n hi.enc lo.enc
    let c ← colMap .and n (← colMap .lt n k.enc w) (← colMap .first n k.enc k.enc .i64 .i64 [] [(.le, 0)])
    let (M, sel) ← whereCol n c
    let ix ← kgather M sel n (← colMap .add n lo.enc k.enc)
    pure ⟨M, ← ValsB.gather (A := .prod (.arr B) .long) M sel (⟨m, lo, hi, f⟩, k), ← ValsB.gather M ix f⟩

/-- **The row `at` on the pairs `X`** (`rowDens`: `atOn`): `atIx` where the index object is `i64`, no row elsewhere. -/
def atRow {N : Obj} {n : USize} (X : Vals (.prod (.arr B) N) n) : Except String (Tab (.prod (.arr B) N) B) :=
  match N, X with
  | .atom .i64, X => atIx X
  | _, _ => .error "at runs from an array and an i64 index"

/-- **`splitAt` (`r = false`), `rsplitAt` (`r = true`) on the pairs `X = (xs, k)`** (`splitOn`): the rows whose count is
nonneg and at most the cell's width (`colMap .and` of `k ≤ hi - lo` and `0 ≤ k`, `whereCol`), each cell `[lo, hi)` to
`[lo, c)` and `[c, hi)` at `c = lo + k` (`hi - k` from the end): two pointers a row, the payload shared. -/
def splitIx (r : Bool) {n : USize} (X : Vals (.prod (.arr B) .long) n) :
    Except String (Tab (.prod (.arr B) .long) (.prod (.arr B) (.arr B))) :=
  match X with
  | (⟨m, lo, hi, f⟩, k) => do
    if 2 ^ 63 ≤ m.toNat then throw s!"splitAt: a payload of {m} rows, past 2^63"
    let w ← colMap .sub n hi.enc lo.enc
    let c ← colMap .and n (← colMap .le n k.enc w) (← colMap .first n k.enc k.enc .i64 .i64 [] [(.le, 0)])
    let (M, sel) ← whereCol n c
    let a ← (if r then colArr .sub n hi.enc k.enc else colArr .add n lo.enc k.enc)
    let aM ← Arr.gather M sel a
    let lM ← Arr.gather M sel lo
    let hM ← Arr.gather M sel hi
    pure ⟨M, ← ValsB.gather (A := .prod (.arr B) .long) M sel (⟨m, lo, hi, f⟩, k), (⟨m, lM, aM, f⟩, ⟨m, aM, hM, f⟩)⟩

/-- **The rows `splitAt`, `rsplitAt` on the pairs `X`** (`rowDens`: `splitOn`): `splitIx` at an `i64` count. -/
def splitRow (r : Bool) {B N : Obj} {n : USize} (X : Vals (.prod (.arr B) N) n) :
    Except String (Tab (.prod (.arr B) N) (.prod (.arr B) (.arr B))) :=
  match N, X with
  | .atom .i64, X => splitIx r X
  | _, _ => .error "splitAt runs from an array and an i64 count"

/-- **`est(Q)` on the arrays `X`** (`estDen`), `Q` the test `q` run on the pairs `D = ran ⟨G, G⟩` of elements of one
array (`G = ∋` on `X`): `Y = D − q(D)` the failing pairs, less the diagonal `ran ⟨V, V⟩` of `V = ran G`; `(xs, b)` of
`G` dropped where `⟨G, G⟩ ≫ π₁` on `Y` reaches it. -/
def est {n : USize} (q : Tab (.prod B B) (.prod B B) → Except String (Tab (.prod B B) (.prod B B)))
    (X : Vals (.arr B) n) : Except String (Tab (.arr B) B) := do
  let G ← mem X
  let P ← pair G G
  let D ← ran P
  let V ← ran G
  let Y ← (← D.diff (← q D)).diff (← ran (← pair V V))
  G.diff (← P.comp (← outl Y.key))

/-- **`front(Q)` on the arrays `X`** (`frontDen`), `Q` the test `q` run on the pairs `D = ran ⟨G, G⟩` of elements of
one array (`G = ∋` on `X`), read on the diagonal: `Δ = diag q D` the pairs `p` with `q p p`; `S = dom (w ≫ Δ)`
the pairs whose swap is in `Δ` (`w = ⟨π₂, π₁⟩` on `D`; `D` holds every swap), `Y = Δ − S` the pairs `(b, c)` where
`b` beats `c` strictly; `(xs, c)` of `G` dropped where `⟨G, G⟩ ≫ π₂` on `Y` reaches it; then `Λ` on `X`. `q` runs
once, and only its diagonal is read, as `est` reads it. -/
def front {n : USize} (q : Tab (.prod B B) (.prod B B) → Except String (Tab (.prod B B) (.prod B B)))
    (X : Vals (.arr B) n) : Except String (Tab (.arr B) (.arr B)) := do
  let G ← mem X
  let P ← pair G G
  let D ← ran P
  let Δ ← diag q D
  let w ← pair (← outr D.key) (← outl D.key)
  let Y ← Δ.diff (← dom (← w.comp Δ))
  lam X (← G.diff (← P.comp (← outr Y.key)))

end Tab

end Rel
