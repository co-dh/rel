module

public import Rel.Run.Canon
public import Rel.Run.Cols
public import Rel.Run.Div
public import Rel.Run.Power
public import Rel.Run.Asc
public import Rel.Run.Comp
public import Rel.Run.Struct
public import Rel.Run.List
public import Rel.Run.SetOps
public import Rel.Run.Fix

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `distinct(x) = firstOcc(x) x` (`Rel.Programs.frameGroup`, `firstOcc(c) = dom(c) asc(ran(agg(c°, at(0))))`) on a
column `x : ℕ ⟶ B`. Where `x` is a frame column whose values are already in runs, the first row of each run (`kseen`
on the values, no `kasc`) is the first position of its value, so the answer is the values gathered there, numbered
`0 … k-1` (`distinctRuns`). That needs the keys to be the positions `0 … n-1` row by row, which no `Known` field
carries (architecture §0), so kernels check it (`keysArePos`); elsewhere the definition's text runs (`distinctText`).
`GenK.filterBy` reads `keysArePos` too. -/

namespace Rel
open Rel.Kernel

namespace Tab

/-- Whether the `n` keys of `x` are the positions `0 … n-1`, row by row: `colMap .ne` against the positions
(`.pos`, as `shiftCol` reads them), then the count of unequal rows (`colPrefixN .add`) is `0`. -/
def keysArePos {B : Obj} (x : Tab .long B) : Except String Bool := do
  let d ← colMap .ne x.n (Arr.enc (t := .i64) x.key) .pos
  pure ((← colPrefixN .add x.n d).2 == 0)

/-- **The runs of a frame column**: where the keys of `x` are the positions (`keysArePos`) and `kseen` answers on its
values (they are in runs, in `kasc` order), the number `k` of runs and the first row `f[j]` of each; `none`
elsewhere. The fast paths of `distinct`, `lastBy` and `sumBy` read their groups here. -/
def runsOf {B : Obj} (x : Tab .long B) : Except String (Option (Nat × Enc)) := do
  if 2 ^ 63 ≤ x.n.toNat then return none
  if !(← x.keysArePos) then return none
  match kseen x.n (← ValsB.cols x.val) with
  | .error _ => return none
  | .ok (k, _, f) => return some (k, f)

/-- **`distinct(x)` on runs** (`runsOf`): position `j` to the value at the `j`-th first row `f[j]` (`kgather`). -/
def distinctRuns {B : Obj} (x : Tab .long B) : Except String (Option (Tab .long B)) := do
  let some (k, f) ← x.runsOf | return none
  return some ⟨k.toUSize, ← Arr.pos k.toUSize, ← ValsB.gather k.toUSize f x.val⟩

/-- **`distinct(x)` as its text** `dom(x) asc(ran(agg(x°, at(0)))) x`: `Λ(x°)` (each value to its positions,
ascending), `at(0)` of each list (the pairs `(ys, 0)`, `atRow`) the first position of each value, their `ran`
numbered by `asc`, then `dom(x)` before and `x` after (`comp`). -/
def distinctText {B : Obj} (x : Tab .long B) : Except String (Tab .long B) := do
  let c ← x.conv
  let L ← Tab.lam c.key c
  let z ← Arr.zeros .i64 L.n
  let H ← Tab.atRow (B := .long) (N := .long) ((L.val, z) : Vals (.prod (.arr .long) .long) L.n)
  let G ← (⟨L.n, L.key, (L.val, z)⟩ : Tab B (.prod (.arr .long) .long)).comp H
  let S ← Tab.asc (← G.ran)
  (← (← x.dom).comp S).comp x

/-- **`distinct(x) = firstOcc(x) x`**: `distinctRuns` where it answers, else `distinctText`. -/
def distinct {B : Obj} (x : Tab .long B) : Except String (Tab .long B) := do
  match ← x.distinctRuns with
  | some t => pure t
  | none => x.distinctText

/-- `kasc`'s grade is a plain `i64` column of its `m` rows: `wordsFoR` of a permutation of `0 … m-1` (`asc_perm`). -/
theorem kasc_grade_col {m : USize} {es : List (AscKey × Enc)} {vs : List Enc} {p : Enc} (h : kasc m es = .ok (vs, p)) :
    Enc.WF .i64 m p ∧ hasNul p = false := by
  obtain ⟨ps, rfl, hperm, -⟩ := Verify.asc_perm m es vs p h
  have hs : m.toNat = (ps.map Nat.toUInt64).toArray.size := by simpa using hperm.length_eq.symm
  exact ⟨(Verify.wordsFoR_closed _ hs).2.2 (by decide) (fun h => absurd h (by decide)), Verify.hasNul_wordsFoR _⟩

/-- **`iasc(c)` on a column keyed by its positions** (`keysArePos`): one `kasc` over `c`'s values, stable, so its grade
`p` is q's `iasc` (ties by position), position `j` to `p[j]`; `none` where the keys are not the positions, the
rows reach `2^63` or `B` has no order code (`Obj.ascBad`: the pairs path names it). -/
def iascPos {B : Obj} (c : Tab .long B) : Except String (Option (Tab .long .long)) := do
  if 2 ^ 63 ≤ c.n.toNat then return none
  if B.ascBad.isSome then return none
  if !(← c.keysArePos) then return none
  let es ← ValsB.cols c.val
  match h : kasc c.n es with
  | .error _ => return none
  | .ok (vs, p) => return some ⟨c.n, ← Arr.pos c.n, Arr.mk p (kasc_grade_col h).1 (kasc_grade_col h).2⟩

/-- **`iasc(c)` as its text**: `asc` of its pairs `(c i, i)` (value first, so `Obj.lt` ties go by position), read at
the position. -/
def iascPairs {I B : Obj} (c : Tab I B) : Except String (Tab .long I) := do
  let T ← Tab.asc (⟨c.n, (c.val, c.key), (c.val, c.key)⟩ : Tab (.prod B I) (.prod B I))
  pure ⟨T.n, T.key, T.val.2⟩

/-- **`iasc(c)`, q's `iasc` of a column** `c : I ⟶ B` (`iascDen`): `iascPos` where it answers, else `iascPairs`. -/
def iasc {I B : Obj} (c : Tab I B) : Except String (Tab .long I) :=
  match I, c with
  | .atom .i64, c => do
    match ← iascPos c with
    | some t => pure t
    | none => iascPairs c
  | _, c => iascPairs c

/-- The last row of each of the `k` runs over `n` rows whose first rows are `f` (ascending): `f[j+1] - 1` (`kgather` one
row on, `- 1`) `kscatter`ed to the rows `0 … k-2` over the fill `n - 1`, the last run's. -/
def runEnds (n k : USize) (f : Enc) : Except String Enc := do
  let nx ← kgather (k - 1) (← shiftCol (k - 1) 1) k f
  kscatter .last (k - 1) .pos (← colMap .first (k - 1) nx nx .i64 .i64 [] [(.add, 0 - 1)]) k (n.toUInt64 - 1)

/-- **The groups of `c` read beside `v` by position**: where `v` has `c`'s rows, both are keyed by the positions and
`c`'s values are in runs (`runsOf`), the count `k ≥ 1` of runs, their first rows `f` and last rows `e` (`runEnds`). -/
def runsBy {C D : Obj} (c : Tab .long C) (v : Tab .long D) : Except String (Option (Nat × Enc × Enc)) := do
  if v.n ≠ c.n then return none
  let some (k, f) ← c.runsOf | return none
  if k = 0 then return none
  if !(← v.keysArePos) then return none
  return some (k, f, ← runEnds c.n k.toUSize f)

/-- **`aggregate`'s text on tables**, `⟨distinct(c), agg(distinct(c) c°, f)⟩` with `agg(R, f) = dom(R) Λ(R) f`: the
group `j` of `distinct` to the list of the positions holding its key (`lam` of `distinct(c) c°` on its domain), then
`f` of that list, given as its table on the lists. -/
def byText {C D : Obj} (c : Tab .long C)
    (f : {n : USize} → Vals (.arr .long) n → Except String (Tab (.arr .long) D)) :
    Except String (Tab .long (.prod C D)) := do
  let d ← c.distinct
  let G ← d.comp (← c.conv)
  let L ← Tab.lam G.key G
  d.pair (← L.comp (← f L.val))

/-- **`lastBy(c, v) = ⟨distinct(c), agg(distinct(c) c°, last v)⟩`** (`Rel.Programs.frameGroup.lastBy`), q's `last v by c`
with the groups numbered by first occurrence: on runs (`runsBy`) group `j` to `c` at its first row and `v` at its last
(`kgather`); else the text (`byText`, `last = unsnoc π₂`). -/
def lastBy {C D : Obj} (c : Tab .long C) (v : Tab .long D) : Except String (Tab .long (.prod C D)) := do
  match ← runsBy c v with
  | some (k, f, e) =>
    pure ⟨k.toUSize, ← Arr.pos k.toUSize, (← ValsB.gather k.toUSize f c.val, ← ValsB.gather k.toUSize e v.val)⟩
  | none => byText c fun X => do let U ← Tab.unsnoc X; (← U.comp (← Tab.outr U.val)).comp v

/-- `sumBy`'s text (`byText`): `L(v)` on the group's positions, then `sum`. -/
def sumByText {C D : Obj} (c : Tab .long C) (v : Tab .long D) : Except String (Tab .long (.prod C D)) :=
  byText c fun X => do let M ← Tab.map v X; M.comp (← Tab.sum M.val)

/-- Whether no run's sum of the `n` words `x` can wrap: `o`, the `or` of their magnitudes (`abs` on load, one
`kscan` over one segment writing only its last row), bounds every `|x i|`, so `n · o < 2^63` keeps every prefix of every
run inside `i64`; `abs` leaves the null `-2^63` at `2^63`, which fails the test. -/
def sumFits (n : USize) (x : Enc) : Except String Bool := do
  let z ← colConst n 0
  let (_, o) ← kscan .or false .i64 .i64 n z [(n, z), (n, x)] [(.abs, 0)] [] true
  pure (n.toNat * (o.getD 0).toNat < 2 ^ 63)

/-- **One column's sum per run**: over `n` rows whose `K` runs `seg` marks and `e` ends, each run's sum of `x` and a
keep word, `1` where that sum exists. Where no sum can wrap (`sumFits`, `i64`) one segmented `kscan .add` cut to the
runs' ends (`groupFold`), every run kept; else `sumTail`'s prefix sums read at the ends, a run kept where no step of it
was bad (its bad words carried by a segmented `kscan .or`). -/
def runSum (u : QAtomicType) (n K : USize) (seg e : Enc) (x : Arr u n) : Except String (Arr u K × Enc) := do
  -- a term, not a do `if`: the do one would copy the branches below into both of its own
  let fits ← (if u = .i64 then sumFits n (Arr.enc x) else pure false : Except String Bool)
  if fits then
    let t ← groupFold .add n seg seg K 0 (Arr.enc x)
    pure (← colArr .or K t t u, ← colConst K 1)
  else
    let (W, bad) ← sumTail "sumBy" u n seg (Arr.enc x)
    let badR := (← kscan .or false .i64 .i64 n seg [(n, ← colConst n 0), (n, bad)]).1
    let bE ← kgather K e n badR
    pure (← Arr.gather K e W, ← colMap .not K bE bE)

/-- **A tuple of columns' sums per run** (`runSum` per atom, q's `select sum a, sum b by k`): the runs are read once for
all of them, and a run is kept where every component's sum exists (`and` of the keep words). -/
def runSums : (D : Obj) → (n K : USize) → (seg e : Enc) → Vals D n → Except String (Vals D K × Enc)
  | .atom u, n, K, seg, e, x => runSum u n K seg e x
  | .prod A B, n, K, seg, e, x => do
    let (a, ka) ← runSums A n K seg e x.1
    let (b, kb) ← runSums B n K seg e x.2
    pure ((a, b), ← colMap .and K ka kb)
  | _, _, _, _, _, _ => throw "sumBy: the values are no tuple of atoms"

/-- **`sumBy(c, v)` on runs**: the segments of `c`'s runs (`seenSeg`), each run's sums of `v`'s columns (`runSums`); a
group whose sum does not exist is dropped (`whereCol`), the others keep their number. -/
def sumByRuns {C D : Obj} (c : Tab .long C) (v : Tab .long D) (k : Nat) (f e : Enc) :
    Except String (Tab .long (.prod C D)) := do
  let K := k.toUSize
  let seg ← seenSeg v.n f K
  let (Z, keep) ← runSums D v.n K seg e v.val
  let (M, sel) ← whereCol K keep
  -- the first rows' values once (`distinct(c)`'s column, as `lastBy`), then at the kept groups
  pure ⟨M, ← Arr.gather M sel (← Arr.pos K), (← ValsB.gather M sel (← ValsB.gather K f c.val), ← ValsB.gather M sel Z)⟩

/-- **`sumBy(c, v) = ⟨distinct(c), agg(distinct(c) c°, L(v) sum)⟩`** (`Rel.Programs.frameGroup.sumBy`), q's `sum v by c`
with `v` an atom or a tuple of them: `sumByRuns` on runs, else the text (`byText`, `L(v)` then `sum`). -/
def sumBy {C D : Obj} (c : Tab .long C) (v : Tab .long D) : Except String (Tab .long (.prod C D)) := do
  match ← runsBy c v with
  | some (k, f, e) => sumByRuns c v k f e
  | none => sumByText c v

/-- **`groups(c) = ⟨distinct(c), agg(distinct(c) c°, 𝟙)⟩`** (`Rel.Programs.frameGroup.groups`), q's `group c`: each
group numbered by first occurrence, its key beside the list of its positions ascending. On runs (`runsBy`) group `j`
is the cell `[f[j], e[j] + 1)` over the positions themselves (`Arr.pos`, no payload stored), so a `take` or `L(v)`
after it reads only the rows it keeps; else the text (`byText`, `𝟙` as `idU`). -/
def groups {C : Obj} (c : Tab .long C) : Except String (Tab .long (.prod C (.arr .long))) := do
  match ← runsBy c c with
  | some (k, f, e) =>
    let Q ← Arr.pos c.n
    let P ← Arr.pos k.toUSize
    let y ← ValsB.gather k.toUSize f c.val
    let lo : Vals .long k.toUSize ← ValsB.gather k.toUSize f (Q : Vals .long c.n)
    let z : Vals .long k.toUSize ← ValsB.gather k.toUSize e (Q : Vals .long c.n)
    let hi ← Arr.shift 1 z
    pure ⟨k.toUSize, P, (y, ⟨c.n, lo, hi, Q⟩)⟩
  | none => byText c fun X => Tab.idU X

end Tab

end Rel