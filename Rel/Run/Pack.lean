module

public import Rel.Run.Cols
public import Rel.Run.SetOps

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `pack`: a table's array payloads cut to the elements its cells read (`Vals.cells`, `ValsB.pack`, `Tab.pack`). Before
`Rel/Run/Comp.lean` so that `Tab.compBlocks` packs its accumulator as `fixOn`'s rounds do. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- **EXPAND** (`doc/finished/rel-kernels.md`) of the `K` widths `w`: `T` output rows, each row's group `G` and its offset `u`
in the group. A prefix sum `P` places the groups (`o = P - w`), `kscatter (.max)` of each group id at its offset,
filled forward by `colPrefix (.max)`, the spare cell `T` cut off by `kgather`; `u = pos - o[G]`. The one scalar read
is the count `T` (`colPrefixN`: the fold result of the prefix sum's `kscan`). -/
def expand (K : USize) (w : Enc) : Except String (USize × Enc × Enc) := do
  match hP : colPrefixN .add K w with
  | .error s => throw s
  | .ok (P, T) =>
    if USize.size ≤ T + 1 then throw s!"expand: {T} output rows past USize"
    let T := T.toUSize
    expandNote s!"the {K} groups of a composition (expand)" T.toNat fun _ => do
      let o ← colMap .sub K P w
      let G ← kgather T .pos (T + 1) (← colPrefix .max (T + 1) (← kscatter .max K o .pos (T + 1) 0))
      pure (T, G, ← colMap .sub T .pos (← kgather T G K o))


/-- `n` cells of the widths `w`, laid out one after another over the payload `pay`: `hi` the running sum of `w`
(`colPrefix .add`, the layout `expand` places its groups by), `lo = hi - w`. -/
def Vals.cells {B : Obj} {T : USize} (n : USize) (w : Enc) (pay : Vals B T) : Except String (Vals (.arr B) n) := do
  let P ← colPrefix .add n w
  pure ⟨T, ← colArr .sub n P w, ← scanArr .first false .i64 .i64 n Option.none [(n, P)], pay⟩

/-- The words of `x` as a nullable column, null in the rows where `big` (a nullable column of `i64` max) is: `min` of the
two, `big` being above every word of `x` there (null orders below, and `min` is null where any source is). -/
def Opt.maskWith {n : USize} (big : Enc) (x : Arr .i64 n) : Except String (Opt .i64 n) :=
  scanOpt .min false .i64 .i64 n none [(n, big), (n, x.enc)]

/-- `x` with every array and set payload cut to the elements its cells read, where at most `1/k` of it is read (`k · T ≤ m`,
`T` the summed widths): the widths EXPANDed, the payload `kgather`ed there, laid out by `Vals.cells`; nested payloads
the same. A payload joined to a copy of itself (`ValsB.concat` in `∪`, `cat`) doubles while its cells read one copy;
the cut at `k = 2` is paid by the dead half, so a round's slices (`uncons`) are not copied each round. `k = 0` cuts
every payload: the payload is then the cells' slices one after another and `lo`, `hi` their running sums, a form
that depends on the cells alone (design §0: a payload past the cells' reach is no part of an `arr` value), which is
what an output file holds (`Table.writeVals`). -/
def ValsB.pack (k : Nat) : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Except String (ValsB o A n)
  | _, .atom _, _, x => pure x
  | _, .prod _ _, _, x => do pure (← ValsB.pack k x.1, ← ValsB.pack k x.2)
  -- a summand's cells (`o = true`) have null bounds in the rows of the other summand: `max` with `0` reads a null as
  -- `0` (null orders below every value), so such a row has width `0` and no payload; the laid-out cells are `min`ed
  -- with `big`, `i64` max where a bound is a value and null where it is null, which keeps the nulls
  | true, .arr _, n, ⟨m, lo, hi, f⟩
  | true, .set _, n, ⟨m, lo, hi, f⟩
  | true, .nonEmpty _, n, ⟨m, lo, hi, f⟩ | true, .vec _ _, n, ⟨m, lo, hi, f⟩ | true, .bag _, n, ⟨m, lo, hi, f⟩ => do
    if 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat then throw s!"pack: {n} cells over {m} elements past 2^63"
    let z ← colConst n 0
    let s ← colMap .max n lo.enc z
    let w ← colMap .sub n (← colMap .max n hi.enc z) s
    if 0 < m.toNat ∧ k * (← colTotal .add n w) ≤ m.toNat then do
      let (T, G, u) ← expand n w
      let ⟨T', lo', hi', f'⟩ ← Vals.cells n w (← ValsB.pack k (← ValsB.gather T (← colMap .add T (← kgather T G n s) u) f))
      let big ← colMap .max n lo.enc lo.enc .i64 .i64 [] [(.and, 0), (.or, 0x7fffffffffffffff)]
      pure ⟨T', ← Opt.maskWith big lo', ← Opt.maskWith big hi', f'⟩
    else pure ⟨m, lo, hi, ← ValsB.pack k f⟩
  | false, .arr _, n, ⟨m, lo, hi, f⟩
  | false, .set _, n, ⟨m, lo, hi, f⟩
  | false, .nonEmpty _, n, ⟨m, lo, hi, f⟩ | false, .vec _ _, n, ⟨m, lo, hi, f⟩ | false, .bag _, n, ⟨m, lo, hi, f⟩ => do
    -- the bounds, widths, their prefix sums and the positions `lo + u` are read signed: each below `n * m + n + m`
    if 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat then throw s!"pack: {n} cells over {m} elements past 2^63"
    let w ← colMap .sub n hi.enc lo.enc
    if 0 < m.toNat ∧ k * (← colTotal .add n w) ≤ m.toNat then do
      let (T, G, u) ← expand n w
      Vals.cells n w (← ValsB.pack k (← ValsB.gather T (← colMap .add T (← kgather T G n lo.enc) u) f))
    else pure ⟨m, lo, hi, ← ValsB.pack k f⟩
  | _, .sum _ _, _, s => match s.view with
    | .opt .. => pure s
    | .gen h tag x y => do pure (ValsB.ofGen h tag (← ValsB.pack k x) (← ValsB.pack k y))
  | _, .one, _, _ => pure ()
  | _, .fix _, _, x => pure x

/-- **`R` with its payloads cut** (`ValsB.pack` of both sides): the same rows in the same order. -/
def Tab.pack {k v : Obj} (R : Tab k v) : Except String (Tab k v) := do
  pure ⟨R.n, ← ValsB.pack 2 R.key, ← ValsB.pack 2 R.val⟩



/-- **The row compare** `P < T` and `P = T`, row by row, as `0`/`1` words: `P ++ T` (`2m` rows) is grouped by `kasc ≫
kseen`, whose group numbers grow with the order, so `<` and `=` of two rows are `<` and `=` of their numbers; `kscatter
.last` through the permutation writes each number back at its input row, `kgather` reads the two halves, `colMap` of
`lt`, `eq`. The order is `asc`'s own, so one path serves every `Obj`. -/
def Vals.cmpRows {A : Obj} {m : USize} (P T : Vals A m) : Except String (Enc × Enc) := do
  let n2 ← catRows m m
  let C ← ValsB.concat n2 P T
  let es ← ValsB.cols C
  let (vs, p) ← kasc n2 es
  let (_, g, _) ← kseen n2 ((es.map (·.1)).zip vs)
  let code ← kscatter .last n2 p g n2 0
  let a ← kgather m .pos n2 code
  let b ← kgather m (← shiftCol m m.toUInt64) n2 code
  pure (← colMap .lt m a b, ← colMap .eq m a b)

/-- The pairs `cellsAscK` decides, with each pair's cell `G` and `1` where it does not ascend (returned so a reader can
name the failing cell). A cell's `hi - lo - 1` adjacent pairs (`0` off `P`) are EXPANDed to one row each, the rows
`lo + u` and `lo + u + 1` of pair `u` gathered and compared by `Vals.cmpRows`; adjacent `<` (`strict`, a set) or
`<` or `=` (a bag, its `lt + eq`) is the whole `Pairwise` by transitivity, so no other pair is read. -/
def cellsAscPairs {o : Bool} {B : Obj} {n m : USize} (strict : Bool) (lo hi : ColB o .i64 n) (f : Vals B m)
    (P : Arr .u1 n) :
    Except String ((T : USize) × Enc × Arr .u1 T) := do
  if 2 ^ 63 ≤ n.toNat * m.toNat + n.toNat + m.toNat then throw s!"set: {n} cells over {m} elements past 2^63"
  let L ← ColB.bound 0 lo
  let d ← colMap .sub n (← ColB.bound 0 hi).enc L.enc .i64 .i64 [] [(.add, 0xffffffffffffffff), (.max, 0)]
  let (T, G, u) ← expand n (← colMap .mul n d P.enc)
  if 2 ^ 63 < 2 * T.toNat then throw s!"set: {T} adjacent pairs past 2^62"
  let s ← kgather T G n L.enc
  let ce ← Vals.cmpRows (← ValsB.gather T (← colMap .add T s u) f)
    (← ValsB.gather T (← colMap .add T s u .i64 .i64 [] [(.add, 1)]) f)
  -- `c + c` in a set, `c + e` (`<` or `=`) in a bag: each word `0`/`1`, so the sum is `0` iff the pair fails
  pure ⟨T, G, ← colArr .add T ce.1 (if strict then ce.1 else ce.2) .u1 .i64 [] [(.eq, 0)]⟩

/-- The set (`strict`) and bag clauses through the kernels (`cellsAscK_ok`), `P` a boolean column: each owned cell
`[lo, hi)` of `f`'s rows ascending in `Obj.lt`, strictly in a set (`cellsAscPairs`). -/
def cellsAscK {o : Bool} {B : Obj} {n m : USize} (strict : Bool) (lo hi : ColB o .i64 n) (f : Vals B m)
    (P : Arr .u1 n) : Except String Unit := do
  (← cellsAscPairs strict lo hi f P).2.2.noneK
    s!"{if strict then "set" else "bag"}: an owned cell is not ascending"

/-- `1` at the rows of `P` with `hi ≤ lo`. -/
def cellsEmpty {o : Bool} {n : USize} (lo hi : ColB o .i64 n) (P : Arr .u1 n) : Except String (Arr .u1 n) := do
  let e ← colArr .ge n (← ColB.bound 0 lo).enc (← ColB.bound 0 hi).enc .u1
  colArr .and n P.enc e.enc .u1

/-- The nonEmpty clause through the kernels (`cellsNonEmptyK_ok`), `P` a boolean column: no row of `cellsEmpty`. -/
def cellsNonEmptyK {o : Bool} {n : USize} (lo hi : ColB o .i64 n) (P : Arr .u1 n) : Except String Unit := do
  (← cellsEmpty lo hi P).noneK "nonEmpty: an owned cell is empty"

/-- `1` at the rows of `P` whose cell `[lo, hi)` does not hold `k` rows: `hi - lo ≠ k` read as `e < P` on bits. -/
def cellsLenBad {o : Bool} {n : USize} (lo hi : ColB o .i64 n) (P : Arr .u1 n) (k : Nat) : Except String (Arr .u1 n) :=
  if 2 ^ 63 ≤ k then throw s!"vec {k}: a tuple of {k} elements past 2^63" else do
  let w ← colMap .sub n (← ColB.bound 0 hi).enc (← ColB.bound 0 lo).enc
  let e ← colArr .eq n w (← colConst n k.toUInt64) .u1
  colArr .lt n e.enc P.enc .u1

/-- The `vec k` clause through the kernels (`cellsLenK_ok`), `P` a boolean column: no row of `cellsLenBad`. -/
def cellsLenK {o : Bool} {n : USize} (lo hi : ColB o .i64 n) (P : Arr .u1 n) (k : Nat) : Except String Unit := do
  (← cellsLenBad lo hi P k).noneK s!"vec {k}: an owned cell does not hold {k} rows"

/-- `cellsLayoutOk` as a check: a literal's cell bounds not in the writers' layout are refused, as `Db.ownMap` refuses
a file's. -/
def cellsLayoutK {o : Bool} {n : USize} (lo hi : ColB o .i64 n) : Except String Unit :=
  unless cellsLayoutOk lo hi do throw s!"cells: bounds of {n} rows not in the writers' layout (`Kernel.foROk`)"

mutual
/-- `ValsB.cellsOkOn` through the kernels (`ValsB.cellsOkOnK_ok`), `P` a boolean column: each clause's kernel check, a
payload checked on the all-`1` mask (`tagCol`). The tree clauses walk the rows, so `P` is read whole once
(`Arr.rowsImpl`, owner decision C). -/
def ValsB.cellsOkOnK : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Arr .u1 n → Except String Unit
  | _, .atom _, _, x, P => ColB.ownedOkK x P
  | _, .one, _, _, _ => pure ()
  | _, .fix F, _, ⟨m, lo, hi, d, f⟩, P => do
    cellsLayoutK lo hi
    cellsBoundsOkK m lo hi P
    let ps := Arr.rowsImpl P
    if let some i := cellTreeBad F lo hi f fun i => ps[i.1]?.getD false then
      throw s!"fix: owned cell {i} is not one tree"
    if let some i := cellDepthBad F lo hi d f fun i => ps[i.1]?.getD false then
      throw s!"fix: owned cell {i} has a node whose d is not its depth"
    Lang.PF.cellsOkOnK f (← tagCol m true)
  | _, .prod _ _, _, x, P => do ValsB.cellsOkOnK x.1 P; ValsB.cellsOkOnK x.2 P
  | _, .arr _, _, ⟨m, lo, hi, f⟩, P => do cellsLayoutK lo hi; cellsBoundsOkK m lo hi P; ValsB.cellsOkOnK f (← tagCol m true)
  | _, .set _, _, ⟨m, lo, hi, f⟩, P => do
    cellsLayoutK lo hi; cellsBoundsOkK m lo hi P; ValsB.cellsOkOnK f (← tagCol m true); cellsAscK true lo hi f P
  | _, .bag _, _, ⟨m, lo, hi, f⟩, P => do
    cellsLayoutK lo hi; cellsBoundsOkK m lo hi P; ValsB.cellsOkOnK f (← tagCol m true); cellsAscK false lo hi f P
  | _, .nonEmpty _, _, ⟨m, lo, hi, f⟩, P => do
    cellsLayoutK lo hi; cellsBoundsOkK m lo hi P; ValsB.cellsOkOnK f (← tagCol m true); cellsNonEmptyK lo hi P
  | _, .vec k _, _, ⟨m, lo, hi, f⟩, P => do
    cellsLayoutK lo hi; cellsBoundsOkK m lo hi P; ValsB.cellsOkOnK f (← tagCol m true); cellsLenK lo hi P k
  | _, .sum a b, _, s, P => sumCellsOkK (fun x P => ValsB.cellsOkOnK (o := true) (A := a) x P)
      (fun y P => ValsB.cellsOkOnK (o := true) (A := b) y P) P (ValsB.view s)
/-- `ValsB.cellsOkOnK` of the columns of `F`'s shape rows. -/
def Lang.PF.cellsOkOnK : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → Arr .u1 n →
    Except String Unit
  | _, _, .one, _, _, _ => pure ()
  | _, _, .const _, _, x, P => ValsB.cellsOkOnK x P
  | _, _, .X _, _, _, _ => pure ()
  | _, _, .sum f g _, _, s, P => sumCellsOkK (fun x P => Lang.PF.cellsOkOnK (o := true) (F := f) x P)
      (fun y P => Lang.PF.cellsOkOnK (o := true) (F := g) y P) P (scView _ s)
  | _, _, .prod _ _ _, _, x, P => do Lang.PF.cellsOkOnK x.1 P; Lang.PF.cellsOkOnK x.2 P
end

/-- `ValsB.cellsOk` through the kernels (`ValsB.cellsOkK_ok`): `ValsB.cellsOkOnK` on the all-`1` mask. -/
def ValsB.cellsOkK {A : Obj} {n : USize} (x : Vals A n) : Except String Unit := do ValsB.cellsOkOnK x (← tagCol n true)
end Rel
