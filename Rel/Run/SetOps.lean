module

public import Rel.Run.Cols

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The Boolean operators `∪`, `∩`, `−` and `⊑` of `Tab` as compositions of the five kernels (PLAN 6.14 W3), on the
encoded columns as they are, as `Tab.canon` (`Rel/Run/Canon.lean`) is. Two tables are concatenated by CONCAT
(`doc/finished/rel-kernels.md`): each side's rows are `kscatter`ed into one output of the summed length, `R`'s at `pos`, `S`'s
at `R.n + pos`, and `colMap .add` sums the two outputs (`Rel/Run/Cols.lean`). `∪` is `Tab.canon` of the
concatenation. `∩` and `−` tag each row with its source (`0` for `R`, `1` for `S`), group the concatenation's rows with
`kasc ≫ kseen`, fold the tags of each group by a segmented `kscan` (`groupFold`; `and`: some row of `R`; `or`: some row of `S`), and keep
the groups whose flag holds, their positions found by `whereCol`. No column is decoded or re-encoded between the
calls. -/

namespace Rel
open  Rel.Kernel Rel.Verify

namespace Tab
variable {k v : Obj}

/-- The rows of `T` where the `0`/`1` words `b` are `1`: `whereCol`, both sides `kgather`ed there. Row order is
kept, so a canonical `T` stays canonical. -/
def keep (T : Tab k v) (b : Enc) : Except String (Tab k v) := do
  let (M, sel) ← whereCol T.n b
  pure ⟨M, ← ValsB.gather M sel T.key, ← ValsB.gather M sel T.val⟩

/-- **`R` then `S`**: the rows of both, `R`'s first (`ValsB.concat` of each side, `n` the summed count `catRows`). -/
def concat (R S : Tab k v) : Except String (Tab k v) := do
  let n ← catRows R.n S.n
  pure ⟨n, ← ValsB.concat n R.key S.key, ← ValsB.concat n R.val S.val⟩

/-- `R.concat S` and its source tag: `0` at `R`'s rows and `1` at `S`'s (`n₂` ones `kscatter`ed to the rows
`R.n + k`, `shiftCol`). -/
def tagged (R S : Tab k v) : Except String (Tab k v × Enc) := do
  let n ← catRows R.n S.n
  pure (⟨n, ← ValsB.concat n R.key S.key, ← ValsB.concat n R.val S.val⟩,
    ← kscatter .last S.n (← shiftCol S.n R.n.toUInt64) (← colConst S.n 1) n 0)

/-- **`R ∪ S`**: `Tab.canon` of the concatenation. -/
def union (R S : Tab k v) : Except String (Tab k v) := R.concat S >>= canon

/-- The segment marks of `n` rows whose `m` runs start at the rows `f` (`kseen`): ones `kscatter`ed to `f`. Built once
per grouping, read by every `groupFold` over it. -/
def seenSeg (n : USize) (f : Enc) (m : USize) : Except String Enc := do
  kscatter .last m f (← colConst m 1) n 0

/-- **The fold of each group of a sorted table** (design §4, rows `∩ −` and `R\S`): over `n` rows in `kasc` order
whose `m` groups `g` are runs marked by `seg` (`seenSeg`), a segmented `kscan` folds `op` over `x` from `z` within each
run, and a group's answer is its run's last row: `ends` keeps exactly those, in row order, which is group order. The
groups `g` and their count `m` are the meaning of the answer (`groupFold_ok`), read by no step. -/
def groupFold (op : Op) (n : USize) (_g seg : Enc) (_m : USize) (z : UInt64) (x : Enc) : Except String Enc := do
  let (o, _) ← kscan op false .i64 .i64 n seg [(n, ← colConst n z), (n, x)] (ends := true)
  pure o

/-- The groups of equal rows of `R.concat S` whose source flags pass `keep`, canonical: `kasc ≫ kseen` over the pair
columns (`m` groups `g`, first sorted rows `f`), the tags in sorted order (`kgather` through `p`), per group the `and`
of its tags (`0` iff it holds a row of `R`) and their `or` (`1` iff it holds a row of `S`) by `groupFold`, `keep` of
the two (one `0`/`1` word per group), `whereCol` of that, and each kept group's first input row gathered. -/
def select (keep : USize → Enc → Enc → Except String Enc) (R S : Tab k v) : Except String (Tab k v) := do
  let (C, tag) ← R.tagged S
  -- the `lt` of `keep` and the group positions read signed: every row index is below `2^63`
  if 2 ^ 63 ≤ C.n.toNat then throw s!"select: {C.n} rows past 2^63"
  let x : Vals (.prod k v) C.n := (C.key, C.val)
  let es ← ValsB.cols x
  let (vs, p) ← kasc C.n es
  let (m, g, f) ← kseen C.n ((es.map (·.1)).zip vs)
  let ts ← kgather C.n p C.n tag
  let seg ← seenSeg C.n f m.toUSize
  let mn ← groupFold .and C.n g seg m.toUSize 1 ts
  let mx ← groupFold .or C.n g seg m.toUSize 0 ts
  let (K, sel) ← whereCol m.toUSize (← keep m.toUSize mn mx)
  let ix ← kgather K (← kgather K sel m.toUSize f) C.n p
  (fun y => ⟨K, y.1, y.2⟩) <$> ValsB.gather K ix x

/-- **`R ∩ S`**: the groups holding a row of each, `and < or` (a `kscan` map of `lt`). -/
def inter (R S : Tab k v) : Except String (Tab k v) :=
  select (fun m mn mx => colMap .lt m mn mx) R S

/-- **`R − S`**: the groups holding no row of `S`, `not` of the `or` (a `kscan` map). -/
def diff (R S : Tab k v) : Except String (Tab k v) :=
  select (fun m _ mx => colMap .not m mx mx) R S

/-- **`S − R`**: the groups holding no row of `R`, read off the `and` itself (a `kscan` map of `last`). `S − R` from
the concatenation `R ++ S`, so a caller whose `R` is the large side keeps it first, where its blocks stay aligned. -/
def rdiff (R S : Tab k v) : Except String (Tab k v) :=
  select (fun m mn _ => colMap .last m mn mn) R S

/-- **`(R ∪ S, S − R)` from one grouping** (`unionDiff_ok`): `R.union S` is `canon` of `R.concat S`, whose `kasc ≫
kseen` is the one `select` runs on the tagged concatenation, so both answers read one sort: `∪` gathers each group's
first row (`Vals.nub`'s tail), `−` is `rdiff`'s tail. `R` first, so the concatenation moves `R`'s blocks whole. -/
def unionDiff (R S : Tab k v) : Except String (Tab k v × Tab k v) := do
  let (C, tag) ← R.tagged S
  -- `Vals.nub`'s guard, so that `R.union S` answers wherever this does (`unionDiff_ok`)
  if 2 ^ 63 ≤ C.n.toNat then throw s!"nub: {C.n} rows at or past 2^63"
  let x : Vals (.prod k v) C.n := (C.key, C.val)
  let es ← ValsB.cols x
  let (vs, p) ← kasc C.n es
  let (m, g, f) ← kseen C.n ((es.map (·.1)).zip vs)
  let iu ← kgather m.toUSize f C.n p
  let u ← ValsB.gather m.toUSize iu x
  let ts ← kgather C.n p C.n tag
  let seg ← seenSeg C.n f m.toUSize
  let mn ← groupFold .and C.n g seg m.toUSize 1 ts
  let mx ← groupFold .or C.n g seg m.toUSize 0 ts
  let (K, sel) ← whereCol m.toUSize (← colMap .last m.toUSize mn mn)
  let ix ← kgather K (← kgather K sel m.toUSize f) C.n p
  let d ← ValsB.gather K ix x
  pure (⟨m.toUSize, u.1, u.2⟩, ⟨K, d.1, d.2⟩)

/-- **The pairs of `D` that the test `q` holds on the diagonal**: `q(D) ∩ D`, `D` coreflexive (a `ran`), so a row `p`
stays where `q` relates `p` to `p`. The one reading of a test `Q` in `front`, `thinL`, `merge`. -/
def diag (q : Tab k k → Except String (Tab k k)) (D : Tab k k) : Except String (Tab k k) := do (← q D).inter D

/-- **`R ⊑ S`**: `R − S` has no row. -/
def le (R S : Tab k v) : Except String Bool := (fun D => D.n == 0) <$> diff R S

/-- **The float sum within segments** (`Lang.sumDen` at the float atom `u`): one segmented `kscan .fadd` from the
seed `z` (`+0`), each word of `v` widened to `f64` on load (`widen u`) and each answer rounded to `u` on store
(`Op.fto u`), so the carry is the unrounded `f64` prefix sum and each row holds it rounded once; a row is bad (`1`)
where that rounding is `2^63` (a NaN). -/
def sumTailF (u : QAtomicType) (n : USize) (seg z v : Enc) : Except String (Arr u n × Enc) := do
  let W ← scanArr .fadd false u u n seg [(n, z), (n, v)] (widen u) [(.fto u, 0)]
  pure (W, ← colMap .first n W.enc W.enc .i64 .i64 [] [(.eq, 0x8000000000000000)])

/-- The error `msg x i` at the first row of `X` flagged `1` in `f` (row `i` of the flagged rows `x`; `Tab.keep` keeps
    row order), none if no row is. `msg` reads that one row by kernel (`Arr.read`), no column decoded. -/
def failAt {A : Obj} {n : USize} (X : Vals A n) (f : Enc) (msg : {m : USize} → Vals A m → Fin m.toNat → String) :
    Except String Unit := do
  let T ← Tab.keep (k := A) (v := A) ⟨n, X, X⟩ f
  if h : 0 < T.n.toNat then throw (msg T.key ⟨0, h⟩) else pure ()

/-- **A sum never wraps** (owner decision L): an answer row fails where a step up to it in its segment wrapped or made
    the null (`bad`) and no value up to it is null (`nv`); a null up to it drops it instead. The answer rows are `ends`,
    every row at `none` (`sums`: each prefix is an answer); at `some e` (`sum`, `sumBy`: the segment's last row) the
    overflow seen is carried there by a segmented `kscan .or`, so a null drops the segment wherever it sits. The error
    names the first bad step of the failing segment: the running sum `d` before it and the value it adds (`W - d`). -/
def sumOvf (what : String) (n : USize) (seg z nv bad : Enc) (ends : Option Enc) (d W : Arr .i64 n) :
    Except String Unit := do
  let nr := (← kscan .or false .i64 .i64 n seg [(n, z), (n, nv)]).1
  let ok ← colMap .not n nr nr
  let msg : {m : USize} → Vals (.prod .long .long) m → Fin m.toNat → String := fun x i =>
    match Arr.read (t := .i64) x.1 i, Arr.read (t := .i64) x.2 i with
    -- the words hold `W = d + v`, so `W - d` is `v` back
    | .ok a, .ok b => s!"{what}: i64 overflow at plus({a.toInt}, {(b - a).toInt})"
    | .error e, _ | _, .error e => s!"{what}: i64 overflow, and reading its row failed: {e}"
  match ends with
  | none => failAt (A := .prod .long .long) (d, W) (← colMap .and n bad ok) msg
  | some e =>
    let o := (← kscan .or false .i64 .i64 n seg [(n, z), (n, bad)]).1
    let err ← colMap .and n e (← colMap .and n o ok)
    if (← colTotal .or n err) = 0 then pure () else
    -- the error path only: each row's segment start (the running max of `seg · pos`), the first failing answer's
    -- start `s`, and the first bad row starting there
    let st ← colPrefix .max n (← colMap .mul n seg .pos)
    let sA ← colArr .add n st z
    let T ← Tab.keep (k := .long) (v := .long) ⟨n, sA, sA⟩ err
    if h : 0 < T.n.toNat then
      let s ← Arr.read (t := .i64) T.key ⟨0, h⟩
      failAt (A := .prod .long .long) (d, W)
        (← colMap .and n bad (← colMap .first n st st .i64 .i64 [] [(.eq, s.toUInt64)])) msg
    else throw s!"{what}: i64 overflow, and its row was not found"

/-- **The left-to-right sum within segments, and its bad rows** (`sumsOn` per key, `sum` per cell): one `kscan` from `0`
over `v` within the segments `seg` (`1` opens one) is each row's prefix sum `W`, a column of `u`. A row is bad (`1`)
where its step is not `stepAt u add`: at `i64` it wrapped (`v` and `W − v` of one sign, `W` of the other) or reads or
makes the null `-2^63`, and a wrap or a made null in a null-free answer (`ends`) is the error (`sumOvf`); at a float atom
(`sumTailF`) its value rounded once from the `f64` sum is `2^63` (a NaN).
Other atoms have no sum here: the error names the cast. -/
def sumTail (what : String) (u : QAtomicType) (n : USize) (seg v : Enc) (ends : Option Enc) :
    Except String (Arr u n × Enc) := do
  let z ← colConst n 0
  match (dependent := true) u with
  | .i64 =>
    let W := (← kscan .add false .i64 .i64 n seg [(n, z), (n, v)]).1
    -- each compare with a constant is one `kscan` post step (`colMap_post`); `x < 0` is `(.gt, 0)`
    let sv ← colMap .first n v v .i64 .i64 [] [(.gt, 0)]
    let d ← colArr .sub n W v
    let ovf ← colMap .and n (← colMap .eq n sv (← colMap .first n d.enc d.enc .i64 .i64 [] [(.gt, 0)])) (← colMap .ne n sv
      (← colMap .first n W W .i64 .i64 [] [(.gt, 0)]))
    let nv ← colMap .first n v v .i64 .i64 [] [(.eq, 0x8000000000000000)]
    let bad ← colMap .or n ovf (← colMap .or n (← colMap .first n W W .i64 .i64 [] [(.eq, 0x8000000000000000)]) nv)
    let Wa ← colArr .add n W z
    sumOvf what n seg z nv bad ends d Wa
    pure (Wa, bad)
  | .f32 => sumTailF .f32 n seg z v
  | .f64 => sumTailF .f64 n seg z v
  | u => throw s!"{what}: values of {repr u} have no sum here; cast them to f32, f64 or i64 first (x $ F)"

/-- **q's `sums` per key** (`rowDens`: `agg(dom(x) (𝟙 × ≥) dom(x), F(x) ⦇[0, plus]⦈)`): `canon` sorts `x` by
`(κ, ν)`, so each key `κ` is one run; `kseen` on the whole key checks `x` simple (one value per `(κ, ν)`, else the
error naming a doubled position), `kseen` on the `κ` columns gives each run's first row, ones `kscatter`ed there are
the segment marks (`groupFold`'s first line), and `sumTail` is each row's prefix sum and its bad word; a segmented
`kscan .or` carries a bad word to the rest of its key, and those rows are dropped (`keep`). -/
def sumsOn {K : Obj} {t u : QAtomicType} (x : Tab (.prod K (.atom t)) (.atom u)) :
    Except String (Tab (.prod K (.atom t)) (.atom u)) := do
  let C ← canon x
  let n := C.n
  let (m, _, f) ← kseen n (← ValsB.cols (A := .prod K (.atom t)) C.key)
  if m ≠ n.toNat then
    let firsts ← seenSeg n f m.toUSize
    let (d, sel) ← whereCol n (← colMap .first n firsts firsts .i64 .i64 [] [(.eq, 0)])
    let p ← ValsB.gather (A := .atom t) d sel C.key.2
    let at0 := if h : 0 < d.toNat then
      match Arr.read (t := t) p ⟨0, h⟩ with
      | .ok v => s!"{t.num v}"
      | .error e => s!"(unread: {e})"
      else "?"
    throw s!"sums: x is not simple: two values at the position {at0} of one key ({n.toNat - m} doubled in all); \
      sums folds one value per (key, position)"
  let (gk, _, fk) ← kseen n (← ValsB.cols C.key.1)
  let seg ← seenSeg n fk gk.toUSize
  let (W, bad) ← sumTail "sums" u n seg (Arr.enc (t := u) C.val) none
  let badR := (← kscan .or false .i64 .i64 n seg [(n, ← colConst n 0), (n, bad)]).1
  keep ⟨n, C.key, W⟩ (← colMap .not n badR badR)

/-- **`sums` at the position object `P`, the value object `V`**: `sumsOn` where `P` is an integer-stored atom
(`intOrd`), whose canon order is its value order, and `V` an atom; the error at any other object. -/
def sums {K : Obj} : {P V : Obj} → Tab (.prod K P) V → Except String (Tab (.prod K P) V)
  | .atom t, .atom .i64, x | .atom t, .atom .f32, x | .atom t, .atom .f64, x =>
    if t.intOrd then sumsOn x else throw s!"sums: positions of {repr t} are not ordered by value"
  | .atom _, .atom u, _ => throw s!"sums: values of {repr u} have no sum here; cast them to f32, f64 or i64 first (x $ F)"
  | .atom _, .prod .., _ | .atom _, .sum .., _ | .atom _, .arr _, _ | .atom _, .one, _ | .atom _, .fix _, _ | .atom _, .set _, _ | .atom _, .nonEmpty _, _ | .atom _, .vec .., _ | .atom _, .bag _, _ =>
    throw "sums: the values are no atom"
  | .prod .., _, _ | .sum .., _, _ | .arr _, _, _ | .one, _, _ | .fix _, _, _ | .set _, _, _ | .nonEmpty _, _, _ | .vec .., _, _ | .bag _, _, _ => throw "sums: the positions are no atom"

end Tab

end Rel
