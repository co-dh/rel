module

public import Rel.Run.Arith
public import Rel.Run.Struct

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The `Tm` constructors `ldiv`, `rdiv`, `lam`, `E`, `nil`, `lt`, `leq` (`Rel/Run/Lang/Tm.lean`) as operators on `Tab`
over the five kernels (PLAN 6.14 W3), on the encoded columns as they are, as `Rel/Run/Comp.lean`. Each operator's
right-hand side is its constructor's denotation (`Rel/Lang/Den.lean`: `ldivDen`, `rdivDen`, `lamDen`, `EDen`,
`nilDen`, `ltDen`, `leqDen`). A denotation total on a whole type (`lamDen`, `EDen`, `nilDen`) is run on the keys in
demand `D`, as the compiled term reads it (`Tm.lam`'s doc). Their laws are in `Rel/RepTabDiv.lean`. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- The `n` words `w` as an `Arr`: `colConst`'s scatter (`kscatter_closed`, `kscatter_plain`). -/
def constArr (n : USize) (w : UInt64) : Except String (Arr .i64 n) :=
  match h : colConst n w with
  | .ok c => .ok (Arr.mk c ((kscatter_closed h).2.2 (t := .i64) rfl (by decide)) (kscatter_plain h rfl))
  | .error s => .error s

/-- **`constArr` is `colConst`** on the array's column. -/
theorem constArr_ok {n : USize} {w : UInt64} {a : Arr .i64 n} (h : constArr n w = .ok a) : colConst n w = .ok a.enc := by
  unfold constArr at h; split at h
  · cases h; rename_i c hc; exact hc
  · cases h

namespace Tab
variable {A B C : Obj}

/-- **`∋` on the arrays `X`, each element with its offset in its cell**: cell `xs` to each `(xs[u], u)`. A cell is
the slice `[lo, hi)` of the payload (`Vals.WF`, which every table keeps: `0 ≤ lo ≤ hi ≤ m`), so its width
`hi - lo` is never negative; EXPAND of the widths, the key the cell `X[G]`, the value the payload at `lo[G] + u` and
`u`. No `canon`: `mem` drops `u`, `bagify` keeps it so that `canon` merges equal cells but no two equal members. -/
def memAt {n : USize} (X : Vals (.arr B) n) : Except String (Tab (.arr B) (.prod B .long)) :=
  match X with
  | ⟨m, lo, hi, f⟩ => do
    -- `.sub`, `.add` read the widths and positions signed: every one is below `n * m + n + m`
    if 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat then throw s!"mem: {n} cells × {m} elements past 2^63"
    let (T, G, u) ← expand n (← colMap .sub n hi.enc lo.enc)
    let g ← kgather T G n lo.enc
    let ix ← colArr .add T g u
    pure ⟨T, ← ValsB.gather (A := .arr B) T G ⟨m, lo, hi, f⟩, (← ValsB.gather T ix.enc f, ← colArr .sub T ix.enc g)⟩

/-- **`∋` on the arrays `X`** (the step `EDen` composes, `(fun xs a => a ∈ xs) ≫ T`): each cell to each of its
elements, `memAt` without the offset, then `canon`. -/
def mem {n : USize} (X : Vals (.arr B) n) : Except String (Tab (.arr B) B) := do
  let t ← memAt X
  Tab.canon ⟨t.n, t.key, t.val.1⟩

/-- **`nil` on the keys `D`** (`nilDen`): each to the empty cell, `lo = hi = 0` over a payload of no rows; no
`canon` (decision J). -/
def nil {n : USize} (D : Vals A n) : Except String (Tab A (.arr B)) := do
  let z ← Arr.zeros .i64 n
  pure ⟨n, D, ⟨0, z, z, ← Vals.none B⟩⟩

/-- **`Λ(r)` on the keys `D`, `r` canonical** (`Tab.Canonical`; `lamDen`): each `a` of `D` to the cell of its values
in `r`, ascending and each once, `[]` where `r` has none. One GROUP over the keys of `D` then `r` (`ValsB.concat`): `kasc` being stable, a
group's sorted rows are its `D` rows (`cD`, input row below `n`), then its `r` rows, which `canon` put in ascending
value order. The cell of group `G` is the sorted rows `[f + cD, f + c)` of the payload `r.val` gathered in sorted
order (a `D` row reads `r`'s row `0`, inside no cell); the groups with `0 < cD` are kept (`whereCol`), keyed by their
first row, a row of `D`. Then `canon`. One chain at every `r`: at `r.n = 0` the payload is `r.val` itself (no row to
gather), and the bounds are clamped to the payload's row count (`min`), so `[0, 0)` there and unchanged otherwise (at
most `N`). At `r.n = 0` it throws where the chain throws (`ValsB.concat` past `2^63` payload rows). -/
def lamOf {n : USize} (D : Vals A n) (r : Tab A B) : Except String (Tab A (.arr B)) := do
  let N ← catRows n r.n
  -- `.lt`, `.sub`, `.max` read positions and counts signed: every one is below `N`
  if 2 ^ 63 ≤ N.toNat then throw s!"lam: {N} rows past 2^63"
  let es ← ValsB.cols (← ValsB.concat N D r.key)
  let (vs, p) ← kasc N es
  let (k, g, f) ← kseen N ((es.map (·.1)).zip vs)
  let K := k.toUSize
  let cD ← kscatter .add N g (← colMap .first N p p .i64 .i64 [] [(.gt, n.toUInt64)]) K 0
  let ⟨m, pay⟩ ← (if r.n = 0 then pure ⟨r.n, r.val⟩ else do
      let ix ← colMap .first N p p .i64 .i64 [] [(.add, 0 - n.toUInt64), (.max, 0)]
      pure ⟨N, ← ValsB.gather N ix r.val⟩ : Except String ((m : USize) × Vals B m))
  let mc ← constArr K m.toUInt64
  let lo0 ← colArr .add K f cD
  let lo ← colArr .min K lo0.enc mc.enc (hF := Or.inr (nulFree₂ lo0.plain mc.plain))
  let hi0 ← colArr .add K f (← kscatter .add N g (← colConst N 1) K 0)
  let hi ← colArr .min K hi0.enc mc.enc (hF := Or.inr (nulFree₂ hi0.plain mc.plain))
  let (M, sel) ← whereCol K (← colMap .first K cD cD .i64 .i64 [] [(.lt, 0)])
  let iD ← kgather M (← kgather M sel K f) N p
  Tab.canon ⟨M, ← ValsB.gather M iD D, ⟨m, ← Arr.gather M sel lo, ← Arr.gather M sel hi, pay⟩⟩

/-- **`Λ(R)` on the keys `D`**: `lamOf` of `canon R`; a caller whose `R` is `Tab.Canonical` already calls `lamOf`. -/
def lam {n : USize} (D : Vals A n) (R : Tab A B) : Except String (Tab A (.arr B)) := R.canon >>= lamOf D

/-- **`r \ s` within `UB`, `UC`, `r`, `s` canonical** (`Tab.Canonical`; `ldivDen`), by counting: `b` of `ran r` to `c`
where `#{a | r a b ∧ s a c} = #{a | r a b}`, no complement (`doc/rel-architecture.zh.typ`, `R\S`): `Q = r° ≫ ⟨𝟙, s⟩`
(`r`, `s` canonical, so `Q`'s rows `(b, (a, c))` are distinct and hold each `a` once; `compOne`, not the blocked
`comp`: with no duplicate to remove, the expansion is `Q` itself and blocks would not lower the peak); GROUP over `(b, c)` and its
row count `cnt` (`groupFold .add`, a segmented `kscan`); the count `d` of `R`'s rows of `b`, read at each group's first row by CODE over
`r.val ++ Q.key` (the run of `r` rows of each `b` group, `groupFold .add` of `p < r.n`, each input row's group by
`kscatter .last` through `p`); the groups with `cnt = d` (`whereCol`). The vacuous part is `(ran UB − ran R) × ran UC`,
and the two are met by `∪`. -/
def ldivOf (r : Tab A B) (s : Tab A C) (UB : Tab B B) (UC : Tab C C) : Except String (Tab B C) := do
  let Q ← (Tab.mk r.n r.val r.key).compOne (Tab.mk s.n s.key (s.key, s.val) : Tab A (.prod A C))
  let x : Vals (.prod B C) Q.n := (Q.key, (Q.val : Vals A Q.n × Vals C Q.n).2)
  let es ← ValsB.cols x
  let (vs, p) ← kasc Q.n es
  let (k, g, f) ← kseen Q.n ((es.map (·.1)).zip vs)
  let K := k.toUSize
  let cnt ← groupFold .add Q.n g (← seenSeg Q.n f K) K 0 (← colConst Q.n 1)
  let N ← catRows r.n Q.n
  -- `.lt` reads positions signed: every one is below `N`
  if 2 ^ 63 ≤ N.toNat then throw s!"ldiv: {N} rows past 2^63"
  let bs ← ValsB.cols (← ValsB.concat N r.val Q.key)
  let (bv, bp) ← kasc N bs
  let (bk, bg, bf) ← kseen N ((bs.map (·.1)).zip bv)
  let cR ← groupFold .add N bg (← seenSeg N bf bk.toUSize) bk.toUSize 0 (← colMap .first N bp bp .i64 .i64 [] [(.gt, r.n.toUInt64)])
  let code ← kscatter .last N bp bg N 0
  let q ← kgather K f Q.n p
  let d ← kgather K (← kgather K (← colMap .first K q q .i64 .i64 [] [(.add, r.n.toUInt64)]) N code) bk.toUSize cR
  let (M, sel) ← whereCol K (← colMap .eq K cnt d)
  let ix ← kgather M sel K q
  let P : Tab B C := ⟨M, ← ValsB.gather M ix Q.key, ← ValsB.gather M ix (Q.val : Vals A Q.n × Vals C Q.n).2⟩
  -- the raw product, as `ldivOfB` unions it: `union` canonises the concatenation once
  let ⟨T, x, y⟩ ← Vals.cross (← (← UB.ran).diff (← r.ran)).key (← UC.ran).key
  P.union ⟨T, x, y⟩

/-- **`R \ S` within `UB`, `UC`**: `ldivOf` of `canon R`, `canon S`; a caller whose `R`, `S` are `Tab.Canonical`
calls `ldivOf`. -/
def ldiv (R : Tab A B) (S : Tab A C) (UB : Tab B B) (UC : Tab C C) : Except String (Tab B C) := do
  ldivOf (← R.canon) (← S.canon) UB UC

/-- **`R / S` within `UA`, `UB`** (`rdivDen`): `(S° \ R°)°` within `UB`, `UA`; `Tab.conv` is no `canon` answer, so
`ldiv`. -/
def rdiv (R : Tab A C) (S : Tab B C) (UA : Tab A A) (UB : Tab B B) : Except String (Tab A B) := do
  (← ldiv (← S.conv) (← R.conv) UB UA).conv

/-- The order `Op` of the atom `t` (`ltAt`, `leAt`): `<` (`s`) or `≤` on the `wideCol` words, IEEE's at a float
atom, signed at every other ordered atom (`ordNum`); the error naming an atom with no order. -/
def ordOp (s : Bool) (t : QAtomicType) : Except String Op :=
  match t with
  | .f32 | .f64 => pure (if s then .flt else .fle)
  | t => if t.ordNum.isSome then pure (if s then .lt else .le)
    else throw s!"{if s then "<" else "≤"} on objects of {repr t}: no order"

/-- `T ∩ op`: the rows of `T` whose words pass `op`, `keep` of `colMap op` of its two columns as the atom `t`'s
order reads them (`wideCol`), one element-wise test per row. -/
def cmpPairs (op : Op) {t : QAtomicType} (T : Tab (.atom t) (.atom t)) : Except String (Tab (.atom t) (.atom t)) := do
  T.keep (← colMap op T.n (← wideCol t T.n T.key.enc) (← wideCol t T.n T.val.enc))

/-- The order test `<` (`lt`) or `≤` on the pairs `X` of the atom `t`: the coreflexive on the pairs whose two words
    pass `ordOp lt t`, compared as `cmpPairs` compares a table's two columns. -/
def cmpAt (lt : Bool) (t : QAtomicType) {n : USize} (X : Vals (.prod (.atom t) (.atom t)) n) :
    Except String (Tab (.prod (.atom t) (.atom t)) (.prod (.atom t) (.atom t))) := do
  let a ← wideCol t n X.1.enc; let c ← wideCol t n X.2.enc
  Tab.keep ⟨n, X, X⟩ (← colMap (← ordOp lt t) n a c)

/-- **The row `s` of `cmpOps` on the pairs `X`** (`rowDens`: `ordDen`): `cmpAt` at their one atom. -/
def cmpOp (s : String) {A B : Obj} {n : USize} (X : Vals A n) : Except String (Tab A B) :=
  match cmpOps.lookup s, A, B, X with
  | some lt, .prod (.atom t) (.atom t'), .prod (.atom u) (.atom u'), X =>
    -- three `if`s, so the casts are `Eq.rec` on `t = t`, which reduce, where an `And.rec` on the proof does not
    if h₁ : t' = t then if h₂ : u = t then if h₃ : u' = t then by subst h₁ h₂ h₃; exact cmpAt lt _ X
    else .error s!"{s} compares two values of one atom" else .error s!"{s} compares two values of one atom"
    else .error s!"{s} runs on pairs of one number object, found {repr t}×{repr t'} to {repr u}×{repr u'}"
  | some _, _, _, _ => .error s!"{s} runs on pairs of one number object"
  | none, _, _, _ => .error s!"{s}: no order"

/-- `K ≫ op ≫ L`: the pairs `(a, c)` of `K × L` whose words pass `op`: CROSS of the two known sides, then
`cmpPairs`. A side not known is `dom U`, exact since the denotation (`ltDen`, `leqDen`) lies inside `U`
(`doc/rel-architecture.zh.typ` §0). -/
def cmpOn (op : Op) {t : QAtomicType} {n m : USize} (K : Vals (.atom t) n) (L : Vals (.atom t) m) :
    Except String (Tab (.atom t) (.atom t)) := do
  cmpPairs op (← cross K L)

/-- **`K ≫ < ≫ L`** at the atom `t` (`ltDen t` on `dom U` when `K = L = dom U`). -/
def lt (t : QAtomicType) {n m : USize} (K : Vals (.atom t) n) (L : Vals (.atom t) m) :
    Except String (Tab (.atom t) (.atom t)) := do cmpOn (← ordOp true t) K L

/-- **`K ≫ ≤ ≫ L`** at the atom `t` (`leqDen t` on `dom U` when `K = L = dom U`). -/
def leq (t : QAtomicType) {n m : USize} (K : Vals (.atom t) n) (L : Vals (.atom t) m) :
    Except String (Tab (.atom t) (.atom t)) := do cmpOn (← ordOp false t) K L

end Tab

end Rel
