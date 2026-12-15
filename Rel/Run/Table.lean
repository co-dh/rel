module

public import Rel.Kernel.Db.Own
public import Rel.Kernel.Gather
public import Rel.Kernel.Scan
public import Rel.Kernel.Seen
public import Rel.Run.Lang.Tm
public import Rel.Run.Lang.Schema
public import Rel.Run.Lang.Elab
public import Rel.Kernel.Db.ObjectFile
public import Rel.Kernel.Db.Csv
public import Rel.Kernel.Cast
public import Rel.Run.Canon
public import Rel.Run.Comp
public import Rel.Run.Lang.Lazy
public import Rel.Run.List
public import Rel.Run.Asc

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # A table directory (PLAN D.9, `doc/dataframe-design.zh.typ` F6)

A directory is a table and a file one column: an own-format file written by `Db.ownWrite` and mapped back by
`Db.ownMap`, its parts taken as they lie, so nothing is decoded, converted or copied. A side's files are the paths
`cols` gives its atom columns under a prefix, the column's name; a positions column has no file (`Db.ownWrite`), so a
frame's key `0 … n-1` is not on disk.

A side is read and written by a `Schema`: each column's files under its name. A side that is not a record is the
one-column schema named by the side, `[("key", A)]` or `[("val", B)]`. The two forms of a table on disk:

- positional, `N ⟶ S`: the value side's columns in `dir`, rows in key order, renumbered `0 … n-1`; no key file
  (`write`, `read`, the renumbering `frame_holds`);
- keyed, `K ⟶ S` with `K` not the positions (q's keyed table, a dictionary from a key table to a value table): two
  positional tables of one length, `dir/key` and `dir/val` (`writeKeyed`, `readKeyed`).

Which form a result takes is decided by its key OBJECT where the program is elaborated (`Expand.emit`), never by
reading the key column. A CSV file is the same two forms in one file, key columns then value columns (IO design D),
read straight into encoded columns (`Db.csvRead`) and written straight from them (`Db.csvWrite`). This is the code `n.io` calls (lib `RelRun`); the laws about it
are in `Rel.Lang.Table`. -/

namespace Rel.Lang.Table

open Rel

/-- The file of the column `q` in the table directory `dir`. -/
def file (dir q : String) : String := (System.FilePath.mk dir / q).toString

/-- One column of a side (`cols`): a side of `1`'s count, or an atom column with its ownership, type and length, as
    it lies: an owned column may hold the word `2^63`, so it is not made an `Opt`. -/
abbrev SideCol := USize ⊕ (o : Bool) × (t : QAtomicType) × (k : USize) × ColB o t k

/-- An atom column at ownership `o` as one with no null: itself where every row is owned, `Opt.toArr` where `Opt`. -/
def ColB.toArr : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → String → Except String (Arr t n)
  | false, _, _, x, _ => .ok x
  | true, _, _, x, what => x.toArr what

/-- A side's atom columns, each with its path in the side: `""` an atom; `.1`/`.2` a product's; `.lo`/`.hi`/`.e`
    an array's bounds and payload; `.tag`/`.l`/`.r` a sum's tags and two summand columns, a band sum
    (`Obj.band`) its one nullable column at the side's own path. A side of `1`
    is `.inl` its count: it has a file like any side (`Db.ownNParts` kind 5), holding the count and no part. -/
def cols : {o : Bool} → (A : Obj) → {n : USize} → ValsB o A n → String → List (String × SideCol)
  | _, .atom _, _, x, p => [(p, .inr ⟨_, _, _, x⟩)]
  | _, .prod a b, _, x, p => cols a x.1 (p ++ ".1") ++ cols b x.2 (p ++ ".2")
  | _, .arr b, _, ⟨_, lo, hi, f⟩, p | _, .bag b, _, ⟨_, lo, hi, f⟩, p =>
    [(p ++ ".lo", .inr ⟨_, _, _, lo⟩), (p ++ ".hi", .inr ⟨_, _, _, hi⟩)] ++ cols b f (p ++ ".e")
  | _, .sum a b, _, s, p => match s.view with
    | .opt _ x => [(p, .inr ⟨true, _, _, x⟩)]
    | .gen _ tag x y => [(p ++ ".tag", .inr ⟨false, _, _, tag⟩)] ++ cols a x (p ++ ".l") ++ cols b y (p ++ ".r")
  | _, .one, n, _, p => [(p, .inl n)]
  -- no column until FIXF-7 (`ValsB` of `fix F` is `Unit`); `Gather`/`Canon` already refuse such a side
  | _, .fix _, _, _, _ => []
  -- a set is stored as its ascending array: the columns of `arr b`
  | _, .set b, _, ⟨_, lo, hi, f⟩, p =>
    [(p ++ ".lo", .inr ⟨_, _, _, lo⟩), (p ++ ".hi", .inr ⟨_, _, _, hi⟩)] ++ cols b f (p ++ ".e")
  | _, .nonEmpty b, _, ⟨_, lo, hi, f⟩, p | _, .vec _ b, _, ⟨_, lo, hi, f⟩, p =>
    [(p ++ ".lo", .inr ⟨_, _, _, lo⟩), (p ++ ".hi", .inr ⟨_, _, _, hi⟩)] ++ cols b f (p ++ ".e")

/-- The columns of the side `x` (`cols` under the prefix `p`) to `file dir <path>` as they are, whatever the cells: an
    atom column through `Db.ownWrite` (positions have no file), a side of `1` through `Db.ownWriteOne`, its count and
    no part. A test of the reader writes a malformed side through it. -/
def writeRaw {A : Obj} {n : USize} (dir p : String) (x : Vals A n) : IO Unit := do
  for (q, c) in cols A x p do
    match c with
    | .inl m => Db.ownWriteOne (file dir q) m
    | .inr ⟨_, t, k, x⟩ => Db.ownWrite (file dir q) t.code.toUInt8 k (ColB.enc x)

/-- The one column writer of a side: `writeRaw` of `x` with its payloads cut to the cells' reach (`ValsB.pack 0`,
    the form that depends on the cells alone), so a file holds the value and not the dead payload an operator left. -/
def writeVals {A : Obj} {n : USize} (dir p : String) (x : Vals A n) : IO Unit := do
  writeRaw dir p (← IO.ofExcept (ValsB.pack 0 x))

/-- The atom column of type `t` mapped from `path` (`Db.ownMap`, which checks the type code, the kind and `Enc.WF`),
    the parts taken as they lie; a refusal is prefixed with `path`, which an OS error already names, and one of a file
    holding another side names that side (`Db.ownHead`, read only on a refusal). -/
def readEnc (t : QAtomicType) (path : String) : IO ((n : USize) × {e : Enc // Enc.WF t n e}) := do
  let ⟨n, e, h⟩ ← tryCatch (Db.ownMap path t) fun
    | .userError s => do
      match ← (Db.ownHead path).toBaseIO with
      | .ok (some u, _) => if u != t then throw (IO.userError s!"{path}: a column of {repr u}, read as {repr t}")
      | .ok (none, _) => throw (IO.userError s!"{path}: a side of `1`, read as a column of {repr t}")
      -- a header `ownHead` refuses too: `ownMap`'s refusal `s` of the same file is the answer, thrown below
      | .error _ => pure ()
      throw (IO.userError s!"{path}: {s}")
    | err => throw err
  return ⟨n, e, h⟩

/-- `readEnc` as a nullable column: a file with the word `2^63` in a non-null row is refused (`Opt.ofEnc`). -/
def readOpt (t : QAtomicType) (path : String) : IO ((n : USize) × Opt t n) := do
  let ⟨n, e, h⟩ ← readEnc t path
  return ⟨n, ← IO.ofExcept (Opt.ofEnc e h path)⟩

/-- The first row the boolean column `b` holds `1` at, `none` where it holds none: `whereArr`, one `Arr.read`. -/
def firstRow {n : USize} (b : Arr .u1 n) : Except String (Option (Fin n.toNat)) := do
  let ⟨K, ps⟩ ← whereArr n b.enc
  if h : 0 < K.toNat then
    let r := (← ps.read ⟨0, h⟩).toInt.toNat
    if hr : r < n.toNat then pure (some ⟨r, hr⟩) else .error s!"where: the row {r} of a column of {n} rows"
  else pure none

/-- `readEnc` of a column that holds no null (an atom side's, `Enc.toArr`), its floats canonical: no row is a NaN
    (`.fne` of the word with itself) or `-0` (`.eq` the word `2^63`), compared as `f64` words (`widen`). -/
def readArr (t : QAtomicType) (path : String) : IO ((n : USize) × Arr t n) := do
  let ⟨n, e, h⟩ ← readEnc t path
  let x ← IO.ofExcept (e.toArr h path)
  if t matches .f32 | .f64 then
    let bad ← IO.ofExcept do
      colArr .or n (← colArr .fne n x.enc x.enc .u1 t (widen t)).enc
        (← colArr .first n x.enc x.enc .u1 t (widen t) [(.eq, 0x8000000000000000)]).enc .u1
    if let some i ← IO.ofExcept (firstRow bad) then
      throw (IO.userError s!"{path}: row {i} holds the {repr t} bit pattern \
        0x{String.mk (Nat.toDigits 16 (t.word (← IO.ofExcept (x.read i))).toNat)}, which is not canonical (a NaN or -0)")
  return ⟨n, x⟩

/-- `y`, read from `fy`, as a column of the side whose count `n` was read from `fx`: the two counts are equal. -/
def same {F : USize → Type} (fx : String) (n : USize) (fy : String) (y : (m : USize) × F m) : IO (F n) :=
  if h : y.1 = n then pure (h ▸ y.2)
  else throw (IO.userError s!"{fy} has {y.1} rows and {fx} has {n}: the columns of one side have one count")

/-- The rows where `x` holds a value, `¬ nulMask`: the rows a summand's cell bound owns. -/
def valMask {t : QAtomicType} {n : USize} (x : Opt t n) : Except String (Arr .u1 n) := do
  let z ← Opt.nulMask x
  colArr .and n z.enc z.enc .u1 .i64 [] [(.not, 0)]

/-- Row `i` of a cell bound as message text, read by the kernels (`Arr.read`, `Opt.read`), a null row as `0`
    (the empty cell, as `ColB.cellBound` reads it); a refused read gives the kernel's error. -/
def ColB.text : {o : Bool} → {n : USize} → ColB o .i64 n → Fin n.toNat → String
  | false, _, x, i => match x.read i with | .ok v => toString v | .error e => e
  | true, _, x, i => match Opt.read x i with | .ok v => toString (v.getD 0) | .error e => e

/-- The atom column of type `t` at ownership `o` from `path`: `readArr` where every row is owned, `readOpt` where a row
    may be the in-band null. -/
def readCol : (o : Bool) → (t : QAtomicType) → (path : String) → IO ((n : USize) × ColB o t n)
  | false, t, path => readArr t path
  | true, t, path => readOpt t path

/-- `k`'s refusal, thrown at the first row of `bad` (`firstRow`) as `msg` names it, else as `what: k's error`: the row is
    looked for only once `k` refused, so the decision stays `k`'s. -/
def failAt {n : USize} (what : String) (k : Except String Unit) (bad : Unit → Except String (Arr .u1 n))
    (msg : Fin n.toNat → String) : IO Unit := do
  if let .error e := k then
    match ← IO.ofExcept (bad () >>= firstRow) with
    | some i => throw (IO.userError (msg i))
    | none => throw (IO.userError s!"{what}: {e}")

/-- Row `i` of the summand leaf `x` (named by `path`), where it and the rows `own` owns disagree, as message text: read
    by the kernels (`Arr.read`, `Opt.read`), one row, never the column decoded. -/
def leafMsg {t : QAtomicType} {n : USize} (path : String) (own : Arr .u1 n) (x : Opt t n) (i : Fin n.toNat) : String :=
  match own.read i with
  | .ok true => s!"{path}: row {i} is a row this summand owns and holds a null: an atom or list bound of a dense sum's \
      summand is a value where its tag names the summand"
  | .ok false => s!"{path}: row {i} is a row the other summand owns and holds {match Opt.read x i with
      | .ok (some y) => s!"the {repr t} word {QAtomicType.word t y}"
      | .ok none => "a null"
      | .error e => e}, not null: a summand of a dense sum is `Opt.fill` where its tag names the other summand"
  | .error e => s!"{path}: {e}"

/-- The atom column `x` at ownership `o` owned on the rows `own` owns (`ColB.ownedOkK`): no null there, the filler
    elsewhere; an `Arr` (`false`) has no unowned row. A bad row is where `own` and the null mask agree. -/
def colFill : {o : Bool} → {t : QAtomicType} → {n : USize} → String → Arr .u1 n → ColB o t n → IO Unit
  | false, _, _, _, _, _ => pure ()
  | true, _, n, path, own, x => failAt path (ColB.ownedOkK (o := true) x own)
      (fun _ => do colArr .eq n own.enc (← Opt.nulMask x).enc .u1) (leafMsg path own x)

/-- The cell bounds of an `arr` or `fix F` side: `colFill` of its `lo` and `hi` files. -/
def cellsFill (dir p : String) {o : Bool} {n : USize} (own : Arr .u1 n) (lo hi : ColB o .i64 n) : IO Unit := do
  colFill (file dir (p ++ ".lo")) own lo; colFill (file dir (p ++ ".hi")) own hi

/-- `fillBad` of a sum side from the view of its columns (`fx`, `fy` descend into the summands), by `sumCellsOkK`'s
    masks: the band no value off `own`, or the tag `false` off `own` and each summand over `own ∧ ¬tag`, `own ∧ tag`. -/
def sumFill (dir : String) {va vb : USize → Type} {n : USize} {bd : Option QAtomicType} (p : String) (own : Arr .u1 n)
    (fx : String → Arr .u1 n → va n → IO Unit) (fy : String → Arr .u1 n → vb n → IO Unit) : SV va vb n bd → IO Unit
  | v@(.opt _ x) => failAt (file dir p) (sumCellsOkK (fun _ _ => .ok ()) (fun _ _ => .ok ()) own v)
      (fun _ => do colArr .or n own.enc (← Opt.nulMask x).enc .u1 .i64 [] [(.not, 0)]) (leafMsg (file dir p) own x)
  | .gen _ tag x y => do
    let ft := file dir (p ++ ".tag")
    failAt ft (do (← colArr .lt n own.enc tag.enc .u1).noneK "sum: a tagged row not owned")
      (fun _ => colArr .lt n own.enc tag.enc .u1) fun i => s!"{ft}: row {i} is not owned by the side and its tag is \
        `true`, not `false`: a dense sum's tag is `false` where its side owns no row"
    fx (p ++ ".l") (← IO.ofExcept (colArr .gt n own.enc tag.enc .u1)) x
    fy (p ++ ".r") (← IO.ofExcept (colArr .and n own.enc tag.enc .u1)) y

/-- The one place a `fix F` side's cells are checked to be trees (`cellTreeBad`) with `d` their depths
(`cellDepthBad`), over the rows `own` owns: past here each owned cell `[lo, hi)` is the preorder rows of exactly one
tree of its shape rows `f`, and `d - d[lo]` is each row's depth in it. -/
def checkTrees (dir p : String) {o : Bool} {n m : USize} (own : Array Bool) (F : Lang.PF Obj true)
    (lo hi : ColB o .i64 n) (d : Arr .i64 m) (f : Lang.PF.Cols false F m) : IO Unit := do
  if let some i := cellTreeBad F lo hi f fun i => own.getD i.1 true then
    throw (IO.userError s!"{file dir (p ++ ".lo")}: row {i} is the cell [{ColB.text lo i}, {ColB.text hi i}), not \
      exactly one tree of the shape rows under {file dir (p ++ ".e")}: a `fix` cell is the preorder of one tree")
  if let some i := cellDepthBad F lo hi d f fun i => own.getD i.1 true then
    throw (IO.userError s!"{file dir (p ++ ".d")}: in row {i}'s cell [{ColB.text lo i}, {ColB.text hi i}), \
      `d - d[lo]` is not each row's preorder depth: a `fix` side's `d` holds its rows' depths")

/-- The one place a `set b` (`strict`) or `bag b` side's cells are checked to ascend in `b.lt`, strictly in a set,
over the rows `own` owns: past here each owned cell is stored ascending (`ValsB.WFOn`, `cellsAscK`); the row of a
refusal is the cell `G[j]` of the first failing pair `j`. -/
def checkAsc (dir p : String) (strict : Bool) (b : Obj) {o : Bool} {n m : USize} (own : Arr .u1 n)
    (lo hi : ColB o .i64 n) (e : ValsB false b m) : IO Unit :=
  failAt (file dir (p ++ ".lo")) (cellsAscK strict lo hi e own)
    (fun _ => do
      let ⟨T, G, bad⟩ ← cellsAscPairs strict lo hi e own
      let some j ← firstRow bad | .error s!"{if strict then "set" else "bag"}: no pair of a refused column fails"
      let r ← (← colArr .and T G G .i64).read j
      colArr .eq n (← Arr.pos n).enc (← colConst n r.toInt.toNat.toUInt64) .u1)
    fun i => s!"{file dir (p ++ ".lo")}: row {i} is the cell [{ColB.text lo i}, {ColB.text hi i}), whose rows under \
      {file dir (p ++ ".e")} do not {if strict then "strictly " else ""}ascend: a `{if strict then "set" else "bag"}` cell holds its elements in \
      ascending order"

/-- Check that every owned non-empty list cell has a payload row (`cellsNonEmptyK`). -/
def checkNonEmpty (dir p : String) {o : Bool} {n : USize} (own : Arr .u1 n) (lo hi : ColB o .i64 n) : IO Unit :=
  failAt (file dir (p ++ ".lo")) (cellsNonEmptyK lo hi own) (fun _ => cellsEmpty lo hi own)
    fun i => s!"{file dir (p ++ ".lo")}: row {i} is an empty list cell [{ColB.text lo i}, {ColB.text hi i})"

/-- Check that every owned `k`-tuple cell holds `k` payload rows (`cellsLenK`). -/
def checkLen (dir p : String) (k : Nat) {o : Bool} {n : USize} (own : Arr .u1 n) (lo hi : ColB o .i64 n) : IO Unit :=
  failAt (file dir (p ++ ".lo")) (cellsLenK lo hi own k) (fun _ => cellsLenBad lo hi own k)
    fun i => s!"{file dir (p ++ ".lo")}: row {i} is the cell [{ColB.text lo i}, {ColB.text hi i}) of a tuple of {k} elements"

mutual
/-- Every summand of the dense sum (or of one inside a summand) in `x`, over the rows `own` owns, holds the filler off
    the rows it owns (`leafFill`; `ValsB.WFOn`'s `OwnedOn` clauses), the tag `false` off `own`, and a summand owns the
    rows of `own` its tag names. `p` is the side's prefix, the paths as in `readValsB`. -/
def fillBad (dir : String) : {o : Bool} → {A : Obj} → {n : USize} → String → Arr .u1 n → ValsB o A n → IO Unit
  | _, .atom _, _, p, own, x => colFill (file dir p) own x
  | _, .prod _ _, _, p, own, x => do fillBad dir (p ++ ".1") own x.1; fillBad dir (p ++ ".2") own x.2
  | _, .arr _, _, p, own, ⟨_, lo, hi, _⟩ => cellsFill dir p own lo hi
  | _, .set b, _, p, own, ⟨_, lo, hi, e⟩ => do cellsFill dir p own lo hi; checkAsc dir p true b own lo hi e
  | _, .bag b, _, p, own, ⟨_, lo, hi, e⟩ => do cellsFill dir p own lo hi; checkAsc dir p false b own lo hi e
  | _, .vec k _, _, p, own, ⟨_, lo, hi, _⟩ => do cellsFill dir p own lo hi; checkLen dir p k own lo hi
  | _, .nonEmpty _, _, p, own, ⟨_, lo, hi, _⟩ => do cellsFill dir p own lo hi; checkNonEmpty dir p own lo hi
  | _, .one, _, _, _, _ => pure ()
  | _, .fix F, _, p, own, ⟨_, lo, hi, d, f⟩ => do
    cellsFill dir p own lo hi; checkTrees dir p (Arr.rowsImpl own) F lo hi d f
  | _, .sum a b, _, p, own, s => sumFill dir p own (fun q w x => fillBad (o := true) (A := a) dir q w x)
      (fun q w y => fillBad (o := true) (A := b) dir q w y) (ValsB.view s)
/-- `fillBad` of the columns of `F`'s shape rows. -/
def _root_.Rel.Lang.PF.fillBad (dir : String) : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → String → Arr .u1 n →
    Lang.PF.Cols o F n → IO Unit
  | _, _, .one, _, _, _, _ => pure ()
  | _, _, .const _, _, p, own, x => fillBad dir p own x
  | _, _, .X _, _, _, _, _ => pure ()
  | _, _, .sum f g _, _, p, own, s => sumFill dir p own (fun q w x => Lang.PF.fillBad (o := true) (F := f) dir q w x)
      (fun q w y => Lang.PF.fillBad (o := true) (F := g) dir q w y) (scView _ s)
  | _, _, .prod _ _ _, _, p, own, x => do
    Lang.PF.fillBad dir (p ++ ".1") own x.1; Lang.PF.fillBad dir (p ++ ".2") own x.2
end

/-- The cell columns `lo`, `hi` of an `arr` or `fix F` side at ownership `o`, read from `p`'s `.lo`, `.hi` files, of one
    count. -/
def readCells (o : Bool) (dir p : String) : IO ((n : USize) × ColB o .i64 n × ColB o .i64 n) := do
  let ⟨n, lo⟩ ← readCol o .i64 (file dir (p ++ ".lo"))
  let hi ← same (F := ColB o .i64) (file dir (p ++ ".lo")) n (file dir (p ++ ".hi")) (← readCol o .i64 (file dir (p ++ ".hi")))
  return ⟨n, lo, hi⟩

/-- Every cell `[lo, hi)` a slice of `m` payload rows, decided by the kernels: no row in `cellBadMask` where every row is
    owned; `cellsBoundsOkK` over the rows the bound `lo` holds a value at (`valMask`) where a row may be null. -/
def cellsOk {n : USize} (m : USize) : {o : Bool} → ColB o .i64 n → ColB o .i64 n → Except String Unit
  | false, lo, hi => do (← cellBadMask m lo hi).noneK "cells"
  | true, lo, hi => do cellsBoundsOkK m lo hi (← valMask lo)

/-- The one place a cell's bounds are checked (PLAN 8.5, `cellsOk`): past here every cell is a slice of its `m` payload
    rows, in the file `fe`. -/
def checkCells {o : Bool} {n : USize} (dir p fe : String) (m : USize) (lo hi : ColB o .i64 n) : IO Unit := do
  failAt s!"{file dir (p ++ ".lo")}, {file dir (p ++ ".hi")}" (cellsOk m lo hi)
    (fun _ => match o, lo, hi with
      | false, lo, hi => cellBadMask m lo hi
      | true, lo, hi => do
        colArr .and n (← cellBadMask m (← ColB.bound 0x8000000000000000 lo)
          (← ColB.bound 0x8000000000000000 hi)).enc (← valMask lo).enc .u1)
    fun i => s!"{file dir (p ++ ".lo")}: row {i} is the cell [{ColB.text lo i}, {ColB.text hi i}), not a slice of the \
      {m} rows of {fe}: a cell [lo, hi) needs 0 ≤ lo ≤ hi ≤ {m}"

/-- A sum side's columns from `p`, read as `readValsB` reads one: the band's one `Opt` column, or the tag and the two
    summands (`rl`, `rr` read each at its path), of the one count. -/
def readSumOf {va vb : USize → Type} (bd : Option QAtomicType) (dir p : String)
    (rl : String → IO (String × (n : USize) × va n)) (rr : String → IO (String × (n : USize) × vb n)) :
    IO (String × (n : USize) × SV va vb n bd) :=
  match bd with
  | some t => do let ⟨n, x⟩ ← readOpt t (file dir p); return (file dir p, ⟨n, .opt rfl x⟩)
  | none => do
    let ft := file dir (p ++ ".tag")
    let ⟨n, tag⟩ ← readArr .u1 ft
    let (_, x) ← rl (p ++ ".l")
    let (_, y) ← rr (p ++ ".r")
    return (ft, ⟨n, .gen rfl tag (← same (F := va) ft n (file dir (p ++ ".l")) x)
      (← same (F := vb) ft n (file dir (p ++ ".r")) y)⟩)

mutual
/-- The inverse of `cols`: the side of object `A` at ownership `o` mapped from the files `cols` names under the prefix `p`
    in `dir`, with its count and the file the count was read from. The columns of one side have its count; a list's
    payload has its own (every row owned). A general sum is a tag and two summands of the sum's count, read at `o = true`
    (a summand's other rows hold the in-band null); a band sum is one `Opt` column. A `fix F` side is a list's `lo`, `hi`,
    then `d` and `F`'s shape columns under `p.e` (`Lang.PF.readCols`). The paths are `cols`'s
    (`TestTable` round-trips each form). -/
def readValsB : (o : Bool) → (A : Obj) → (dir p : String) → IO (String × (n : USize) × ValsB o A n)
  | o, .atom t, dir, p => do let ⟨n, x⟩ ← readCol o t (file dir p); return (file dir p, ⟨n, x⟩)
  | o, .prod a b, dir, p => do
    let (fx, ⟨n, x⟩) ← readValsB o a dir (p ++ ".1")
    let (fy, y) ← readValsB o b dir (p ++ ".2")
    return (fx, ⟨n, x, ← same (F := ValsB o b) fx n fy y⟩)
  | o, .arr b, dir, p => do
    let ⟨n, lo, hi⟩ ← readCells o dir p
    let (_, ⟨m, e⟩) ← readValsB false b dir (p ++ ".e")
    checkCells dir p (file dir (p ++ ".e")) m lo hi
    return (file dir (p ++ ".lo"), ⟨n, m, lo, hi, e⟩)
  | o, .bag b, dir, p => do
    let ⟨n, lo, hi⟩ ← readCells o dir p
    let (_, ⟨m, e⟩) ← readValsB false b dir (p ++ ".e")
    checkCells dir p (file dir (p ++ ".e")) m lo hi
    unless o do checkAsc dir p false b (← IO.ofExcept (tagCol n true)) lo hi e
    return (file dir (p ++ ".lo"), ⟨n, m, lo, hi, e⟩)
  | o, .set b, dir, p => do
    let ⟨n, lo, hi⟩ ← readCells o dir p
    let (_, ⟨m, e⟩) ← readValsB false b dir (p ++ ".e")
    checkCells dir p (file dir (p ++ ".e")) m lo hi
    -- a summand's cells are checked over the rows it owns, from the outermost sum (`fillBad`)
    unless o do checkAsc dir p true b (← IO.ofExcept (tagCol n true)) lo hi e
    return (file dir (p ++ ".lo"), ⟨n, m, lo, hi, e⟩)
  | o, .vec k b, dir, p => do
    let ⟨n, lo, hi⟩ ← readCells o dir p
    let (_, ⟨m, e⟩) ← readValsB false b dir (p ++ ".e")
    checkCells dir p (file dir (p ++ ".e")) m lo hi
    -- a summand's cells are checked over the rows it owns, from the outermost sum (`fillBad`)
    unless o do checkLen dir p k (← IO.ofExcept (tagCol n true)) lo hi
    return (file dir (p ++ ".lo"), ⟨n, m, lo, hi, e⟩)
  | o, .nonEmpty b, dir, p => do
    let ⟨n, lo, hi⟩ ← readCells o dir p
    let (_, ⟨m, e⟩) ← readValsB false b dir (p ++ ".e")
    checkCells dir p (file dir (p ++ ".e")) m lo hi
    -- a summand's cells are checked over the rows it owns, from the outermost sum (`fillBad`)
    unless o do checkNonEmpty dir p (← IO.ofExcept (tagCol n true)) lo hi
    return (file dir (p ++ ".lo"), ⟨n, m, lo, hi, e⟩)
  -- the summands' filler is checked once, from the outermost sum (`fillBad` descends into the nested ones)
  | o, .sum a b, dir, p => do
    let (ft, ⟨n, v⟩) ← readSumOf (Obj.band a b) dir p (readValsB true a dir) (readValsB true b dir)
    if let .gen .. := v then unless o do fillBad (o := o) (A := .sum a b) dir p (← IO.ofExcept (tagCol n true)) v.cols
    return (ft, ⟨n, v.cols⟩)
  | o, .fix F, dir, p => do
    let ⟨n, lo, hi⟩ ← readCells o dir p
    let fd := file dir (p ++ ".d")
    let ⟨m, d⟩ ← readArr .i64 fd
    let e ← Lang.PF.readCols false F dir fd (p ++ ".e") m
    checkCells dir p fd m lo hi
    -- a summand's cells are checked over the rows it owns, from the outermost sum (`fillBad`)
    unless o do checkTrees dir p (Array.replicate n.toNat true) F lo hi d e
    return (file dir (p ++ ".lo"), ⟨n, m, lo, hi, d, e⟩)
  -- a side of `1`: its file holds its count and no part (`Db.ownWriteOne`)
  | _, .one, dir, p => do
    match ← Db.ownHead (file dir p) with
    | (none, n) => return (file dir p, ⟨n, ()⟩)
    | (some t, _) => throw (IO.userError s!"{file dir p}: a column of {repr t}, read as a side of `1`")
/-- The columns of `m` shape rows of `F` (the count `d`, in the file `fd`, gave) mapped from the files under `p`: a
    constant's side, a sum's band or tag and summands, a product's two halves, as `readValsB` reads them. -/
def _root_.Rel.Lang.PF.readCols (o : Bool) : {b : Bool} → (F : Lang.PF Obj b) → (dir fd p : String) → (m : USize) →
    IO (Lang.PF.Cols o F m)
  | _, .one, _, _, _, _ => pure ()
  | _, .const A, dir, fd, p, m => do
    let (fx, x) ← readValsB o A dir p
    same (F := ValsB o A) fd m fx x
  | _, .X _, _, _, _, _ => pure ()
  | _, .sum f g hc, dir, fd, p, m => do
    let (ft, ⟨n, v⟩) ← readSumOf (Obj.band (f.app fun _ => .one) (g.app fun _ => .one)) dir p
      (fun q => do let x ← Lang.PF.readCols true f dir fd q m; return (file dir q, ⟨m, x⟩))
      (fun q => do let y ← Lang.PF.readCols true g dir fd q m; return (file dir q, ⟨m, y⟩))
    let v ← same (F := fun k => SV (fun l => Lang.PF.Cols true f l) (fun r => Lang.PF.Cols true g r) k
      (Obj.band (f.app fun _ => .one) (g.app fun _ => .one))) fd m ft ⟨n, v⟩
    if let .gen .. := v then unless o do
      Lang.PF.fillBad (o := o) (F := .sum f g hc) (n := m) dir p (← IO.ofExcept (tagCol m true)) v.cols
    return v.cols
  | _, .prod f g _, dir, fd, p, m => do
    return (← Lang.PF.readCols o f dir fd (p ++ ".1") m, ← Lang.PF.readCols o g dir fd (p ++ ".2") m)
end

/-- `readValsB` of a side every row of which is owned: the sides of a table. -/
abbrev readVals (A : Obj) (dir p : String) := readValsB false A dir p

/-- The columns of `R`, a schema reversed (`Schema.objR`'s order), from `x`: each column's files under its name. -/
def writeCols {n : USize} (dir : String) : (R : Schema) → Vals (Schema.objR .long .prod R) n → IO Unit
  | [], _ => pure ()
  | [f], x => writeVals (A := f.2) dir f.1 x
  | f :: g :: R, x => do writeCols dir (g :: R) x.1; writeVals (A := f.2) dir f.1 x.2

/-- The columns of `R`, a schema reversed, read from their files under their names, with their one count and the file
    it was read from. -/
def readCols (dir : String) : (R : Schema) → IO (String × (n : USize) × Vals (Schema.objR .long .prod R) n)
  | [] => throw (IO.userError s!"{dir}: {Schema.noColumn}")
  | [f] => readVals f.2 dir f.1
  | f :: g :: R => do
    let (fx, ⟨n, x⟩) ← readCols dir (g :: R)
    let (fy, y) ← readVals f.2 dir f.1
    return (fx, ⟨n, x, ← same (F := Vals f.2) fx n fy y⟩)

/-- The texts `ts` as a column of `[C]` (`writeDict`'s form), each a cell of its UTF-8 bytes. -/
def textCol (ts : List String) : (n : USize) × Vals (.arr (.atom .char)) n :=
  let bs := ts.toArray.map String.toUTF8
  -- the cells' bounds: `ends[i]` the bytes before cell `i`
  let ends : Array Nat := bs.foldl (fun e b => e.push (e.back?.getD 0 + b.size)) #[0]
  let cs := bs.foldl (· ++ ·) ByteArray.empty
  ⟨bs.size.toUSize, cs.size.toUSize, Arr.ofFn .i64 _ (fun i => (ends[i.val]?.getD 0).toUInt64),
    Arr.ofFn .i64 _ (fun i => (ends[i.val + 1]?.getD 0).toUInt64), Arr.ofFn .char _ (fun i => (cs[i.val]?.getD 0).toUInt64)⟩

/-- The name of a side's column order in its directory, q's `.d`: the schema's names as a text column (`textCol`). -/
def dName : String := ".d"

/-- The side of schema `S` in the directory `dir`, one file per column (an atom column) or per atom of it (`cols`),
    named by the column; the names in order as `.d` (`dName`), from which `readSchema` reads `S` back. -/
def write {n : USize} (S : Schema) (dir : String) (x : Vals S.obj n) : IO Unit := do
  IO.ofExcept S.check; IO.FS.createDirAll dir
  writeVals (A := .arr (.atom .char)) dir dName (textCol S.names).2; writeCols dir S.reverse x

/-- `objOf?` with `k` more steps: each step is a part, and a part that is found is a file of `dir`, so the entries of
    `dir` bound the depth and the recursion is on `k`, never on the growing name. -/
def objOfK (dir : String) : Nat → String → IO (Option Obj)
  | 0, _ => pure none
  | k + 1, p => do
    -- a directory is no column file, whatever name (`""`) reaches it
    let has (q : String) : IO Bool := do return (← System.FilePath.pathExists (file dir q)) && !(← System.FilePath.isDir (file dir q))
    let need (q : String) : IO Obj := do
      let some a ← objOfK dir k q | throw (IO.userError s!"{file dir q}: no column file, a part of the side {file dir p}")
      pure a
    if ← has p then
      return some ((← Db.ownHead (file dir p)).1.elim .one .atom)
    if ← has (p ++ ".lo") then return some (.arr (← need (p ++ ".e")))
    if ← has (p ++ ".tag") then return some (.sum (← need (p ++ ".l")) (← need (p ++ ".r")))
    match ← objOfK dir k (p ++ ".1") with
    | some a => return some (.prod a (← need (p ++ ".2")))
    | none => return none

/-- The object of the side stored under `p` in `dir`, read back from its files, the converse of `cols`'s paths: a file
    at `p` is an atom (its header's type code) or a side of `1` (`Db.ownHead`); `p.lo` a list, `p.tag` a sum, `p.1` a
    pair; `none` when no file of `dir` is stored under `p`, and always ends: the depth is bounded by the entries of
    `dir` (`objOfK`). -/
def objOf? (dir p : String) : IO (Option Obj) := do
  unless ← System.FilePath.isDir dir do return none
  objOfK dir ((← System.FilePath.readDir dir).size + 1) p


/-- The frame of the value side `x`: its key the positions `0 … n-1`, which are on no file. -/
def frame {B : Obj} {n : USize} (x : Vals B n) : Except String (Tab .long B) := (Arr.pos n).map fun P => ⟨n, P, x⟩

/-- A database's one symbol dictionary `D : ℕ ⟶ [C]` (design §0.2, §4.3), q's sym file: distinct texts, row `i` the
    text of id `i`, append-only, so a new text takes the next id and an id never changes. Being distinct, id equality
    is text equality; text order is `rank`'s. -/
abbrev Dict := Tab .long (.arr (.atom .char))

/-- The dictionary of no text. -/
def Dict.empty : Except String Dict :=
  frame (⟨0, Arr.ofFn .i64 0 (·.elim0), Arr.ofFn .i64 0 (·.elim0), Arr.ofFn .char 0 (·.elim0)⟩ :
    Vals (.arr (.atom .char)) 0)


/-- intern the texts `x` into `D` (design §0.2), no kernel of its own: `R : ℕ ⟶ [C]` the texts by row, the new texts
    `N = ran R − ran D`, each to its first row `F = Λ((R ≫ N)°) ≫ uncons ≫ π₁ : [C] ⟶ ℕ`; `D'` is `D` then the texts of
    `F°` (first-row order), renumbered; each row's id `R ≫ D'°`. `D`'s rows are kept, so no stored id changes. -/
def intern {n : USize} (what : String) (D : Dict) (x : Vals (.arr (.atom .char)) n) :
    Except String (Dict × Arr .sym n) := do
  let R ← frame x
  let N ← (← R.ran).diff (← D.ran)
  let L ← Tab.lam N.key (← (← R.comp N).conv)
  let F ← L.comp (← Tab.uncons L.val)
  -- `canon` puts `F°` in first-row order: `conv` sorts nothing (decision J) and `F` is in text order
  let D' ← frame (← D.concat (← (← (⟨F.n, F.key, F.val.1⟩ : Tab (.arr (.atom .char)) .long).conv).canon)).val
  match hI : R.comp (← D'.conv) with
  | .error s => .error s
  | .ok I =>
    if hn : I.n = n then
      -- the ids are a composition's, so `foR` (`comp_val_foR`): an `i64` column of them is a `sym` one
      pure (D', hn ▸ Arr.mk (t := .sym) (Arr.enc I.val) (by
        have w := I.val.wf; obtain ⟨md, pk, he⟩ := Tab.comp_val_foR hI; rw [he] at w ⊢
        simpa [Enc.WF, QAtomicType.width] using w) I.val.plain)
    else .error s!"{what}: {I.n} ids for {n} texts"

/-- `rank = iasc(D)° : ℕ ⟶ ℕ`, an id to its text's position in text order: `iasc(D) = asc(ran D) ≫ D°`, so
    `rank = D ≫ asc(ran D)°`. It reads `D` alone: when `D` grows only `rank` is recomputed, never a data column. -/
def rank (D : Dict) : Except String (Tab .long .long) := do D.comp (← (← Tab.asc (← D.ran)).conv)

/-- The symbol relation `I : A ⟶ sym` as its ids `A ⟶ ℕ`: a `sym` column is its ids (`Enc.WF`), so the payload is
    taken as it lies and its well-formedness carried over by proof, never re-decided (`Arr.of`) or read. -/
def symIds {A : Obj} (I : Tab A (.atom .sym)) : Tab A .long :=
  ⟨I.n, I.key, Arr.mk (Arr.enc (t := .sym) I.val) (by
    have h := I.val.wf; generalize Arr.enc (t := .sym) I.val = e at h ⊢; cases e <;> simp_all [Enc.WF, QAtomicType.width])
    I.val.plain⟩

/-- The dictionary `D : ℕ ⟶ [C]` as the relation `sym ⟶ [C]`: row `i` is the text of id `i` (`Dict`), so the ids `0 … n-1`
    are the key as a `sym` column (a frame's `pos` key is no `sym` payload). The one term of the language for the
    program's dictionary (`dictionary D : S ⟶ [C]`), so `unenum(I) = I ≫ D` composes language terms. -/
def dictRel (D : Dict) : Tab (.atom .sym) (.arr (.atom .char)) := ⟨D.n, Arr.ofFn .sym D.n (·.val.toUInt64), D.val⟩

/-- q's unenumerate: `unenum(I) = I ≫ D`, the symbol relation `I : A ⟶ sym` with each id replaced by its text in its
    library's dictionary `D`, a composition and no kernel of its own. A symbol column meets only columns of its own
    library (`progLib`); its texts meet any text and intern into any library. An id past `D` has no text, so the
    answer is short and refused. -/
def unenum {A V : Obj} (what : String) (D : Tab .long V) (I : Tab A (.atom .sym)) : Except String (Tab A V) := do
  let T ← (symIds I).comp D
  if T.n = I.n then pure T
  else .error s!"{what}: {I.n.toNat - T.n.toNat} of {I.n} ids are past the dictionary of {D.n} texts"

/-- `K ≫ rank : sym ⟶ ℕ`, each symbol of the column `K` to the position of its text in text order (owner decision J),
    the one place order enters a symbol. An id past the dictionary has no rank, so the answer is short and refused;
    ranks are `Int64`, so a dictionary of `2^63` texts is refused. -/
def symRanked (what : String) (D : Dict) {n : USize} (K : Vals (.atom .sym) n) :
    Except String (Tab (.atom .sym) .long) := do
  let P ← (symIds (⟨n, K, K⟩ : Tab (.atom .sym) (.atom .sym))).comp (← rank D)
  unless P.n = n do .error s!"{what}: {n.toNat - P.n.toNat} of {n} ids are past the dictionary of {D.n} texts"
  unless D.n.toNat < 2 ^ 63 do .error s!"{what}: the dictionary of {D.n} texts has ranks past Int64"
  pure P

/-- **`asc(P)` on `sym` by text order**, `asc(R° ≫ R) ≫ R°` with `R = K ≫ rank` for the set `K = dom P` (design
    §4.3): the ranks of the set numbered by `asc` at `i64`, each read back as its symbol, so `j ↦ a` with `a` the `j`-th
    smallest text. -/
def symAsc (D : Dict) (P : Tab (.atom .sym) (.atom .sym)) : Except String (Tab .long (.atom .sym)) := do
  let R ← symRanked "asc" D (← P.dom).key
  let C ← R.conv
  (← Tab.asc (← C.comp R)).comp C

/-- The texts of the ids `y` through the dictionary `D`: `unenum` of the frame of `y`, row `i` its id. -/
def decode {n : USize} (what : String) (D : Dict) (y : Arr .sym n) : Except String (Vals (.arr (.atom .char)) n) := do
  let T ← unenum what D (← frame y)
  if h : T.n = n then pure (h ▸ T.val) else .error s!"{what}: internal: `unenum` answered {T.n} rows for {n} ids"

/-- The schema of the side in `dir`, for a program that declares none (`schema S from "dir"`, `dataframe-design` F1):
    the names from its `.d`, each column's object from its files (`objOf?`). -/
def readSchema (dir : String) : IO Schema := do
  let (fd, ⟨_, x⟩) ← readVals (.arr (.atom .char)) dir dName
  let S ← (← IO.ofExcept (frame x)).toArray.foldrM (init := []) fun (_, b) S => do
    let some n := String.fromUTF8? ⟨(b.map fun c => c.toNat.toUInt8).toArray⟩
      | throw (IO.userError s!"{fd}: a column name that is no UTF-8 text")
    let some o ← objOf? dir n | throw (IO.userError s!"{dir}: no file of the column '{n}' that {fd} names")
    pure ((n, o) :: S)
  IO.ofExcept ((Schema.check S).mapError (s!"{fd}: " ++ ·)); pure S

/-- The object `objOf?` reads back from the files of `A`: an in-band sum (`Obj.band`) is its one nullable column, a file of
    the atom `t` (`cols`), so it is stored as `t`; the rest as it is. -/
def stored : Obj → Obj
  | .atom t => .atom t
  | .prod a b => .prod (stored a) (stored b)
  | .arr b => .arr (stored b)
  | .set b => .set (stored b)
  | .nonEmpty b | .vec _ b | .bag b => .arr (stored b)
  | .sum a b => match Obj.band a b with
    | some t => .atom t
    | none => .sum (stored a) (stored b)
  | .one => .one
  | .fix F => .fix F

/-- The declared schema `S` against the `.d` of `dir` (`readSchema`): a column declared and not on disk, on disk and
    not declared, or at another object is the error naming the column and both objects. The columns are compared by
    name, never by position, as `readCols` finds each by its name. A directory with no `.d` (data written before
    `Table.write` wrote one) is not checked and reads as it always did. -/
def checkDisk (S : Schema) (dir : String) : IO Unit := do
  unless (← objOf? dir dName).isSome do return
  let fd := file dir dName
  let D ← readSchema dir
  for (c, o) in S do
    match D.lookup c with
    | none => throw (IO.userError s!"{fd}: column {c} is not on disk, declared {(oexpOf o).1.show}")
    | some d => unless d == stored o do throw (IO.userError s!"{fd}: column {c} is {(oexpOf d).1.show}, declared {(oexpOf o).1.show}")
  for (c, d) in D do
    unless S.any (·.1 == c) do throw (IO.userError s!"{fd}: column {c} is {(oexpOf d).1.show} on disk, not declared")

/-- The side of schema `S` read from `dir`: the columns `S` names, each at its declared object, all of one count; a
    missing file, another atom type or another count is the error naming the file, and a `.d` that differs from `S`
    the error `checkDisk` names. Every reader of a declared table (`read`, `readKeyed`) comes through here. -/
def readSide (S : Schema) (dir : String) : IO (String × (n : USize) × Vals S.obj n) := do
  IO.ofExcept S.check; checkDisk S dir; readCols dir S.reverse

/-- The positional table of schema `S` in `dir`: its rows' key the positions. -/
def read (S : Schema) (dir : String) : IO (Tab .long S.obj) := do
  let (_, ⟨_, x⟩) ← readSide S dir; IO.ofExcept (frame x)

/-- A keyed table, q's dictionary from a key table to a value table: the key side's columns in `dir/key`, the value
    side's in `dir/val`, row `i` of each the pair `i` of `t`. -/
def writeKeyed (K S : Schema) (dir : String) (t : Tab K.obj S.obj) : IO Unit := do
  write K (file dir "key") t.key; write S (file dir "val") t.val

/-- A keyed table's rows sorted by key with equal rows merged (`Tab.canon`), as every kernel takes a table: a file's
    row order and duplicates are not kept, a relation being a set; its error after `what`. -/
def canon {K B : Obj} (what : String) (t : Tab K B) : Except String (Tab K B) := t.canon.mapError (s!"{what}: " ++ ·)

/-- The keyed table of key schema `K` and value schema `S` in `dir`: `dir/key` and `dir/val`, of one count. -/
def readKeyed (K S : Schema) (dir : String) : IO (Tab K.obj S.obj) := do
  let (fk, ⟨n, k⟩) ← readSide K (file dir "key")
  let (fv, v) ← readSide S (file dir "val")
  IO.ofExcept (canon dir ⟨n, k, ← same fk n fv v⟩)

/-- The database directory `db`'s dictionary: the ordinary text column `sym` (`writeVals` at `[C]`) and its `rank`
    the long column `sym.rank`; the own format has no kind of its own for either. -/
def writeDict (db : String) (D : Dict) : IO Unit := do
  writeVals (A := .arr (.atom .char)) db "sym" D.val
  writeVals (A := .long) db "sym.rank" (← IO.ofExcept (rank D)).val

/-- The converse of `writeDict`: the texts refused unless distinct (`ran` keeps every row), the rank file unless it is
    `rank` of them. -/
def readDict (db : String) : IO (Dict × Tab .long .long) := do
  let (fd, ⟨d, x⟩) ← readVals (.arr (.atom .char)) db "sym"
  let D ← IO.ofExcept (frame x)
  let u ← IO.ofExcept D.ran
  unless u.n = d do throw (IO.userError s!"{fd}: {d.toNat - u.n.toNat} of {d} texts repeat one before them")
  let K ← IO.ofExcept (rank D)
  let (fr, ⟨m, r⟩) ← readVals .long db "sym.rank"
  -- both keyed by the ids `0 …`, so equal iff of one count and `frame r ∩ K` keeps all of `K`, met encoded
  unless m == K.n && (← IO.ofExcept ((← IO.ofExcept (frame r)).inter K)).n == K.n do
    throw (IO.userError s!"{fr}: not the rank of the dictionary {fd}")
  return (D, K)

/-- A symbol column in `dir` under `p`: its ids, the column `p`; the texts are the database's one dictionary
    (`writeDict`). -/
def writeSym {n : USize} (dir p : String) (y : Arr .sym n) : IO Unit := writeVals (A := .atom .sym) dir p y

/-- The symbol columns of the side `x` (`cols` under `p`), each refused unless every id has a text in `D`: its ids
    `unenum` through `dom D` (the ids alone, no text gathered), the column named as its file in `dir`. -/
def checkSyms {A : Obj} {n : USize} (dir p : String) (D : Dict) (x : Vals A n) : Except String Unit := do
  let E ← D.dom
  for (q, c) in cols A x p do
    if let .inr ⟨_, .sym, _, y⟩ := c then
      let _ ← unenum (file dir q) E (← frame (B := .atom .sym) (← ColB.toArr y (file dir q)))

/-- The converse of `writeSym`: the ids at `p`, refused unless each has a text in `D` (`checkSyms`). -/
def readSym (D : Dict) (dir p : String) : IO ((n : USize) × Arr .sym n) := do
  let (_, ⟨n, y⟩) ← readVals (.atom .sym) dir p
  IO.ofExcept (checkSyms (A := .atom .sym) dir p D y)
  return ⟨n, y⟩

mutual
/-- Whether `A` has a symbol atom: a side of it then holds ids into a library's dictionary. -/
def symIn : Obj → Bool
  | .atom t => decide (t = .sym)
  | .prod a b | .sum a b => symIn a || symIn b
  | .arr a => symIn a
  | .set a | .nonEmpty a | .vec _ a | .bag a => symIn a
  | .one => false
  | .fix F => Lang.PF.symIn F
/-- `symIn` of the constants of `F`: the shape rows hold a symbol where a constant's side does. -/
def _root_.Rel.Lang.PF.symIn : {b : Bool} → Lang.PF Obj b → Bool
  | _, .one => false
  | _, .const A => symIn A
  | _, .X _ => false
  | _, .sum f g _ | _, .prod f g _ => Lang.PF.symIn f || Lang.PF.symIn g
end

/-- The library of the table directory `dir` (§0.2, q's database root): the directory holding it, where the one
    dictionary of every table in it lies (`writeDict`, the files `sym` and `sym.rank`). Where a table lies is the one
    record of its library. -/
def lib (dir : String) : String :=
  match ((System.FilePath.mk dir).components.reverse.dropWhile (·.isEmpty)).drop 1 with
  | [] => "."
  | [""] => "/"
  | cs =>(System.mkFilePath cs.reverse).toString

/-- The dictionary of the library `L` (`readDict`), empty in a library with none yet; a dictionary with some of its
    files missing is refused, naming them. -/
def libDict (L : String) : IO Dict := do
  let E ← IO.ofExcept Dict.empty
  let ps := (cols (.arr (.atom .char)) E.val "sym").filterMap fun | (q, .inr _) => some (file L q) | _ => none
  let gone ← ps.filterM fun f => return !(← System.FilePath.pathExists f)
  if gone.length == ps.length then return E
  unless gone.isEmpty do throw (IO.userError s!"{L}: the library's dictionary lacks the files {gone}")
  return (← readDict L).1

/-- `D` as the dictionary of the library `L`, append-only (§0.2, q's sym file): `L`'s dictionary must be the first
    rows of `D`, so no id stored in `L` changes and `D`'s texts past them are appended; else the first id where the two
    differ is named. -/
def writeLib (L : String) (D : Dict) : IO Unit := do
  let old ← libDict L
  -- the first rows of `D` iff `old ⊑ D` (both keyed by the ids `0 …`), met on the encoded tables
  let X ← IO.ofExcept (old.diff D)
  if h : 0 < X.n.toNat then
    throw (IO.userError s!"{L}: the library's dictionary of {old.n} texts and the program's of {D.n} differ at id \
      {← IO.ofExcept (X.key.read ⟨0, h⟩)}; a dictionary is append-only, so these ids are not of this library")
  unless old.n == D.n do IO.FS.createDirAll L; writeDict L D

/-- An own table a program reads, `r` reading it from `dir`: its symbol columns' ids taken as they lie, the program's
    dictionary `D` being its library's (`progLib`), and refused unless each has a text in `D` (`checkSyms`). -/
def readOwn {A B : Obj} (D : Dict) (dir : String) (r : IO (Tab A B)) : IO (Tab A B) := do
  let t ← r
  IO.ofExcept (do checkSyms dir "key" D t.key; checkSyms dir "val" D t.val)
  return t

/-- An own table a program writes to `dir` with the schemas `K` and `S`, `w` writing it: when a column is a symbol
    column, the program's dictionary `D` first appended to the library's (`writeLib`), so no stored id is ever without
    its text; the ids then written as they lie. -/
def writeOwn (D : Dict) (K S : Schema) (dir : String) (w : IO Unit) : IO Unit := do
  if (K ++ S).any (symIn ·.2) then writeLib (lib dir) D
  w

/-- The library of a program (§0.2): the one library (`lib`) of every own table it reads or writes with a symbol
    column, `ts` each table's name, directory and schemas; `none` when no own table has one. Two of them in two
    libraries are refused, naming both: their ids are of two dictionaries and the program holds one, so their symbol
    columns cannot meet. -/
def progLib (ts : List (String × String × Schema × Schema)) : Except String (Option String) := do
  let r ← ts.foldlM (init := (none : Option (String × String))) fun acc (x, p, K, S) =>
    if !(K ++ S).any (symIn ·.2) then pure acc else match acc with
      | none => pure (some (x, lib p))
      | some (y, L) => if L == lib p then pure acc else .error s!"the symbol columns of `{y}` are ids in the \
          library {L} and those of `{x}` in the library {lib p}, two dictionaries, so they cannot meet; convert one \
          to its texts with `unenum` (`I ≫ D`)"
  pure (r.map (·.2))

/-- A part of a CSV file, typed: whether it may hold the null `o`, its atom `t`, count `n` and column (`ColB`). -/
abbrev Part := (o : Bool) × (t : QAtomicType) × (n : USize) × ColB o t n

/-- `Db.csvRead`'s parts `es` as `Part`s, each typed at its type in `ts` by the read's proof. -/
def Part.ofRead : (ts : List (Bool × QAtomicType)) → (es : List (USize × Enc)) → Db.Csv.AllTyped ts es → List Part
  | (false, t) :: ts, (n, e) :: es, h => ⟨false, t, n, Arr.mk e h.1.1 (h.1.2.1 rfl)⟩ :: ofRead ts es h.2
  | (true, t) :: ts, (n, e) :: es, h => ⟨true, t, n, Opt.mk e h.1.1 (h.1.2.2 rfl)⟩ :: ofRead ts es h.2
  | _, _, _ => []

/-- The first part of `es` as an atom column of type `t` at ownership `o` (`ColB`: `Arr` where every row is owned, `Opt`
    where a row may be the in-band null), as the part's type says, never decided again: a part of no null serves an `Opt`
    too; its count, and the parts left over. -/
def encCol (o : Bool) (t : QAtomicType) (path : String) : List Part →
    Except String ((n : USize) × ColB o t n × List Part)
  | ⟨o', t', k, x⟩ :: es =>
    if h : t' = t then match o, o', h with
      | false, false, rfl | true, true, rfl => pure ⟨k, x, es⟩
      | true, false, rfl => do pure ⟨k, ← Opt.ofArr x path, es⟩
      | false, true, rfl => .error s!"{path}: a nullable {repr t} column part of {k} rows where one of no null is read"
    else .error s!"{path}: a {repr t'} column part of {k} rows where a {repr t} column is read"
  | [] => .error s!"{path}: no column part left for a {repr t} column"

/-- The cell columns `lo`, `hi` of an `arr` or `fix F` side from the first two parts of `es`, of one count. -/
def encCells (o : Bool) (path : String) (es : List Part) :
    Except String ((n : USize) × ColB o .i64 n × ColB o .i64 n × List Part) := do
  let ⟨n, lo, es⟩ ← encCol o .i64 path es
  let ⟨m, hi, es⟩ ← encCol o .i64 path es
  if h : m = n then pure ⟨n, lo, h ▸ hi, es⟩ else .error s!"{path}: list bounds of {n} and {m} rows"

/-- A sum side's columns from the parts `es`, read as `encValsB` reads one: the band's one nullable column, or the tag and
    the two summands (`el`, `er` take their parts), of the one count. -/
def encSumOf {va vb : USize → Type} (path : String) (bd : Option QAtomicType)
    (el : List Part → Except String ((n : USize) × va n × List Part))
    (er : List Part → Except String ((n : USize) × vb n × List Part)) (es : List Part) :
    Except String ((n : USize) × SV va vb n bd × List Part) :=
  match bd with
  | some t => do let ⟨k, x, es⟩ ← encCol true t path es; pure ⟨k, .opt rfl x, es⟩
  | none => do
    let ⟨n, tag, es⟩ ← encCol false .u1 path es
    let ⟨l, x, es⟩ ← el es
    let ⟨r, y, es⟩ ← er es
    if h : l = n then
      if h' : r = n then pure ⟨n, .gen rfl tag (h ▸ x) (h' ▸ y), es⟩
      else .error s!"{path}: sum tags of {n} and a right summand of {r} rows"
    else .error s!"{path}: sum tags of {n} and a left summand of {l} rows"

mutual
/-- A side of object `A` at ownership `o` from its atom columns' encodings `es`, each with its count, in `cols`' order (a
    sum's tag and two summands of the sum's count, a band sum's one nullable column, a list's bounds and payload, a
    `fix F` side's bounds, `d` and the columns of `F`'s shape rows), the
    converse of `csvEncs`: each entered as `readValsB` enters a mapped one; the side's count, and the parts left over. -/
def encValsB (path : String) : (o : Bool) → (A : Obj) → List Part →
    Except String ((n : USize) × ValsB o A n × List Part)
  | o, .atom t, es => encCol o t path es
  | o, .prod a b, es => do
    let ⟨n, x, es⟩ ← encValsB path o a es
    let ⟨m, y, es⟩ ← encValsB path o b es
    if h : m = n then pure ⟨n, (x, h ▸ y), es⟩ else .error s!"{path}: columns of {n} and {m} rows on one side"
  | o, .arr b, es => do
    let ⟨n, lo, hi, es⟩ ← encCells o path es
    let ⟨k, f, es⟩ ← encValsB path false b es
    pure ⟨n, ⟨k, lo, hi, f⟩, es⟩
  | o, .set b, es => do
    let ⟨n, lo, hi, es⟩ ← encCells o path es
    let ⟨k, f, es⟩ ← encValsB path false b es
    pure ⟨n, ⟨k, lo, hi, f⟩, es⟩
  | o, .nonEmpty b, es | o, .vec _ b, es | o, .bag b, es => do
    let ⟨n, lo, hi, es⟩ ← encCells o path es
    let ⟨k, f, es⟩ ← encValsB path false b es
    pure ⟨n, ⟨k, lo, hi, f⟩, es⟩
  | _, .sum a b, es => do
    let ⟨n, v, es⟩ ← encSumOf path (Obj.band a b) (encValsB path true a) (encValsB path true b) es
    pure ⟨n, v.cols, es⟩
  | o, .fix F, es => do
    let ⟨n, lo, hi, es⟩ ← encCells o path es
    let ⟨m, d, es⟩ ← encCol false .i64 path es
    let ⟨e, es⟩ ← Lang.PF.encCols path false F m es
    pure ⟨n, ⟨m, lo, hi, d, e⟩, es⟩
  -- a side of `1`: its part (a CSV column of its one element's code, or a sum's empty right side) gives the count
  | _, .one, ⟨_, _, n, _⟩ :: es => pure ⟨n, (), es⟩
  | _, .one, [] => .error s!"{path}: no column part left for a side of `1`"
/-- The columns of `m` shape rows of `F` from the parts `es`, as `encValsB` enters a side's. -/
def _root_.Rel.Lang.PF.encCols (path : String) (o : Bool) : {b : Bool} → (F : Lang.PF Obj b) → (m : USize) →
    List Part → Except String (Lang.PF.Cols o F m × List Part)
  | _, .one, _, es => pure ((), es)
  | _, .const A, m, es => do
    let ⟨n, x, es⟩ ← encValsB path o A es
    if h : n = m then pure (h ▸ x, es) else .error s!"{path}: a shape column of {n} rows, the tree has {m} nodes"
  | _, .X _, _, es => pure ((), es)
  | _, .sum f g _, m, es => do
    let ⟨n, v, es⟩ ← encSumOf path (Obj.band (f.app fun _ => .one) (g.app fun _ => .one))
      (fun es => do let ⟨x, es⟩ ← Lang.PF.encCols path true f m es; pure ⟨m, x, es⟩)
      (fun es => do let ⟨y, es⟩ ← Lang.PF.encCols path true g m es; pure ⟨m, y, es⟩) es
    if h : n = m then pure ((h ▸ v).cols, es) else .error s!"{path}: a shape sum of {n} rows, the tree has {m} nodes"
  | _, .prod f g _, m, es => do
    let ⟨x, es⟩ ← Lang.PF.encCols path o f m es
    let ⟨y, es⟩ ← Lang.PF.encCols path o g m es
    pure ((x, y), es)
end

/-- `encValsB` of a side every row of which is owned: the sides of a table. -/
abbrev encVals (path : String) (A : Obj) (es : List Part) := encValsB path false A es

/-- The atom types of `A` when it is a product of atoms (the `S` of a CSV `1+S`), in column order; none for any other object. -/
def atomTypes : Obj → Option (List QAtomicType)
  | .atom t => some [t]
  | .prod a b => return (← atomTypes a) ++ (← atomTypes b)
  | _ => none

/-- The CSV shape of each nullable column of a `1+S` (`Obj.opt S`): the one column `opt` where `1+S` is in-band
    (`Obj.band`), else one `null` column per atom of `S`. The one decision every CSV reader and writer reads
    (`Expand.ioCols`, `toCsv`, `ofCsv`), so the header and the parts cannot disagree. -/
def nullShape (S : Obj) : Db.CsvShape := if (Obj.band .one S).isSome then .opt else .null

/-- The parts of a side of object `A`, `ps` in `cols`' order, as its CSV columns' parts (`Db.CsvShape.atoms`), with
    the parts left over. A nullable `1+S` (`Obj.opt`, `Expand.csvLeaves`) is one nullable column per atom of `S`, each
    with its own copy of the sum's tags (swapped), positions and null values; every other part as it lies. -/
def toCsv (path : String) : Obj → List Part → Except String (List Part × List Part)
  | .atom _, x :: ps => pure ([x], ps)
  | .prod a b, ps => do let (x, ps) ← toCsv path a ps; let (y, ps) ← toCsv path b ps; pure (x ++ y, ps)
  | .arr (.atom _), lo :: hi :: e :: ps => pure ([lo, hi, e], ps)
  -- the column of a `1` is its one element's name in every row
  | .one, x :: ps => pure ([x], ps)
  -- the in-band `1+V` (`Obj.band`) is its one `Opt` part, the CSV column of shape `opt` as it lies; any other `1+S`
  -- drops its left side's `1` part: a null is an empty field
  | .opt a, ps => match nullShape a, ps with
    | .opt, x :: ps => pure ([x], ps)
    -- the parts are the dense sum's (`cols`: tag, the left `1`, `n`-row summands with a null at the other rows); each atom
    -- becomes the extern's (tag swapped, position, non-null values), `denseVals`' converse: the position is the count
    -- of rows of the row's own side before it, the values are the summand at the `where` of the tag's `1` rows
    | .null, tg :: _ :: ps => do
      let some ts := atomTypes a | .error s!"{path}: a `1+S` whose `S` is no product of atoms has no CSV columns"
      unless ts.length ≤ ps.length do .error s!"{path}: too few parts for a `1+S`"
      let ⟨n, tg, _⟩ ← encCol false .u1 path [tg]
      -- the tags swapped between the two sides (`A+B ≅ B+A`): the extern lays a nullable field out as `V+1` (tag `1`
      -- at a null), the language's nullable is `1+V` (`Obj.opt`)
      let e ← colArr .first n tg.enc tg.enc .u1 .i64 [] [(.not, 0)]
      let own ← colPrefix .add n tg.enc
      let oth ← colPrefix .add n e.enc
      let own ← colMap .sub n own tg.enc
      let oth ← colMap .sub n oth e.enc
      let i ← colArr .add n (← colMap .mul n e.enc oth) (← colMap .mul n tg.enc own)
      let (m, w) ← whereCol n tg.enc
      let vs ← (ps.take ts.length).mapM fun ⟨o, t, _, y⟩ => do pure (⟨o, t, m, ← ColB.gather m w y⟩ : Part)
      pure (vs.flatMap fun v => [⟨false, .u1, n, e⟩, ⟨false, .i64, n, i⟩, v], ps.drop ts.length)
    | .null, _ => .error s!"{path}: too few parts for a `1+S`"
    | _, _ => .error s!"{path}: too few parts for a `1+S`"
  | _, _ => .error s!"{path}: a side whose object is no CSV column set (a list of no atom, a sum of no `1+S`), or too few parts"

/-- `k` groups of three parts from the front of `cs` (one CSV nullable column's tags, positions, values), and the
    parts left. -/
def triples {α : Type} : Nat → List α → Option (List (α × α × α) × List α)
  | 0, cs => some ([], cs)
  | k + 1, t :: i :: v :: cs => (triples k cs).map fun (g, cs) => ((t, i, v) :: g, cs)
  | _ + 1, _ => none

/-- The values `(m, v)` of one CSV nullable atom column (`ofCsv`: the `m` non-null rows only) as the dense summand column of
    `n` rows (`ValsB true`): row `j` holds the value at position `i j` of its side where the extern's tag `e` (`1` at a
    null) is `0`, and the in-band null where it is `1`. One `kgather` at `i + m·e` over `v` followed by as many nulls as
    `e` has: a null row's position is the count of nulls before it, so it lands in the nulls after the `m` values. -/
def denseVals (path : String) (t : QAtomicType) {n : USize} (e : Arr .u1 n) (i v : Part) : Except String Part := do
  let ⟨k, i, _⟩ ← encCol false .i64 path [i]
  unless k = n do .error s!"{path}: positions of {k} rows beside tags of {n}"
  let ⟨m, x, _⟩ ← encCol true t path [v]
  let nn := (← tagCount n true e).toUSize
  let y ← Opt.concat (n := (← catRows m nn)) x (← Opt.nuls t nn)
  let ix ← colMap .add n (Arr.enc i) (← colMap .first n e.enc e.enc .i64 .i64 [] [(.mul, m.toUInt64)])
  pure ⟨true, t, n, ← Opt.gather n ix y⟩

/-- The converse of `toCsv`: the side `A`'s parts in `cols`' order from its CSV columns' parts `cs`, the header names
    of those columns `ns` in step, with what is left of both. The nullable columns of one `1+S` are null in the same
    rows (the `1` is every field of `S` empty): their tags must agree, else the first row where two differ is named. -/
def ofCsv (path : String) : Obj → List Part → List String → Except String (List Part × List Part × List String)
  | .atom _, x :: cs, _ :: ns => pure ([x], cs, ns)
  | .prod a b, cs, ns => do
    let (x, cs, ns) ← ofCsv path a cs ns; let (y, cs, ns) ← ofCsv path b cs ns; pure (x ++ y, cs, ns)
  | .arr (.atom _), lo :: hi :: e :: cs, _ :: ns => pure ([lo, hi, e], cs, ns)
  | .opt a, cs, ns => if nullShape a = .opt then match cs, ns with
      | x :: cs, _ :: ns => pure ([x], cs, ns)
      | _, _ => .error s!"{path}: no column part or header name left for a nullable column"
    else do
    let some ts := atomTypes a | .error s!"{path}: a `1+S` whose `S` is no product of atoms has no CSV columns"
    let some ((t, i, v) :: g, cs) := triples ts.length cs | .error s!"{path}: too few column parts for {ts.length} nullable columns"
    let some c := ns.head? | .error s!"{path}: no header name left for a nullable column"
    let ⟨n, x, _⟩ ← encCol false .u1 path [t]
    for ((t', _), c') in g.zip ns.tail do
      let ⟨m, y, _⟩ ← encCol false .u1 path [t']
      let y : Arr .u1 n ← if h : m = n then pure (h ▸ y)
        else .error s!"{path}: nullable columns '{c}' of {n} rows and '{c'}' of {m}"
      -- the kernels decide (`.ne` then `firstRow`); the two rows are read only for the message
      if let some j ← firstRow (← colArr .ne n x.enc y.enc .u1) then
        let s (z : Bool) := if z then "empty (null)" else "not empty"
        .error s!"{path}: data row {j.val + 1}: column '{c}' is {s (← x.read j)} and column '{c'}' is {s (← y.read j)}; \
          the columns of one `1+S` are empty together, and all of them empty is the `1`"
    -- the dense sum's parts (`cols`): the tag, swapped as the extern's is `1` at a null (`V+1`, as `toCsv` swaps it); the left `1` of
    -- `n` rows, no column; each atom of `S` as `n` rows with a null where the tag is (`denseVals`), the extern's
    -- positions `i` and non-null values dropped
    let ds ← (ts.zip (v :: g.map (·.2.2))).mapM fun (ty, ve) => denseVals path ty x i ve
    let sw ← colArr .first n (Arr.enc x) (Arr.enc x) .u1 .i64 [] [(.not, 0)]
    pure ([⟨false, .u1, n, sw⟩, ⟨false, .i64, n, Arr.mk .pos trivial rfl⟩] ++ ds, cs, ns.drop ts.length)
  | .one, x :: cs, _ :: ns => pure ([x], cs, ns)
  | _, _, _ => .error s!"{path}: a side whose object is no CSV column set (a list of no atom, a sum of no `1+S`), or too few parts"

/-- The parts `es` read under `Db.Csv.symText cols`, each symbol column's three text parts replaced by its ids' one part
    (`intern`) into the one dictionary `D`, left to right; the grown dictionary. -/
def internCsv (path : String) (D : Dict) : Db.CsvCols → List Part → Except String (List Part × Dict)
  | [], es => pure (es, D)
  | (c, s, t, _) :: cols, es =>
    if t = .sym then do
      let ⟨n, x, es⟩ ← encVals path (.arr (.atom .char)) es
      let (D, y) ← intern s!"{path}: column '{c}'" D x
      let (es, D) ← internCsv path D cols es
      pure (⟨false, .sym, n, y⟩ :: es, D)
    else do
      let (rest, D) ← internCsv path D cols (es.drop s.encs)
      pure (es.take s.encs ++ rest, D)

/-- The CSV file `path` as the table `K ⟶ S`, its symbol columns interned into the database's dictionary `D`, its
    header `cols` (the key's columns then the value's, `Db.CsvCols`), its fields split at `sep` (`,` CSV, `\t` TSV), each column read straight into its encoding
    (`Db.csvRead`, `ofCsv`, `encVals`), a symbol column as its texts then interned (`internCsv`); `K = []`: positions,
    the frame of its rows (`frame`), else keyed, its rows canonical (`canon`). The answer carries the grown `D`. A
    program's CSV inputs (`n.io`) are each read into the `D` the one before grew, so two files' equal texts are one id
    (§0.2) and `∪`, `∩`, join meet on ids. -/
def readCsvDict (D : Dict) (K S : Schema) (cols : Db.CsvCols) (path : String) (sep : UInt8 := 44) :
    IO (Tab K.obj S.obj × Dict) := do
  let cs ← IO.ofExcept ((Db.Csv.symText cols).mapError (s!"{path}: " ++ ·))
  let (n, ⟨es, h⟩) ← Db.csvRead path cs sep
  let (es, ds) ← IO.ofExcept (internCsv path D cols (Part.ofRead (Db.Csv.types cs) es h))
  let side (R : Schema) (es : List Part) (ns : List String) :
      Except String (Vals R.obj n × List Part × List String) := do
    let (ps, es, ns) ← ofCsv path R.obj es ns
    let ⟨m, x, rest⟩ ← encVals path R.obj ps
    unless rest.isEmpty do .error s!"{path}: {rest.length} column parts past a side"
    if h : m = n then pure (h ▸ x, es, ns) else .error s!"{path}: a side of {m} rows in a file of {n}"
  let done (es : List Part) : Except String Unit :=
    unless es.isEmpty do .error s!"{path}: {es.length} column parts past the schema"
  let ns := cols.map (·.1)
  match (dependent := true) K with
  | [] => IO.ofExcept (do let (v, es, _) ← side S es ns; done es; pure (← frame v, ds))
  | K => IO.ofExcept (do
    let (k, es, ns) ← side K es ns
    let (v, es, _) ← side S es ns
    done es; pure (← canon path ⟨n, k, v⟩, ds))

/-- The encodings of the side `x`'s CSV columns' parts with their counts (`toCsv` of `cols`' order), as
    `Db.CsvShape.atoms` lists them; which objects a CSV column may be is `Db.Csv.schema`'s to say. -/
def csvEncs {A : Obj} {n : USize} (path : String) (x : Vals A n) : Except String (List Part) := do
  -- a side of `1` stores no column; its CSV part is its one element's code `0` in each of its rows
  let ps ← (cols A x "").mapM fun
    | (_, .inl k) => return ⟨false, .i64, k, ← constArr k 0⟩
    | (_, .inr p) => return p
  let (cs, rest) ← toCsv path A ps
  unless rest.isEmpty do .error s!"{path}: {rest.length} column parts past a side"
  pure cs

/-- The converse of `internCsv`: each symbol column's ids part replaced by its texts' three parts, decoded through
    the database's dictionary `D` (`decode`); a symbol column with no dictionary is refused. -/
def decodeCsv (path : String) (ds : Option Dict) : Db.CsvCols → List Part → Except String (List Part)
  | [], es => pure es
  | (c, s, t, _) :: cols, es =>
    if t = .sym then do
      let ⟨_, t', _, y⟩ :: es := es | .error s!"{path}: no part left for the symbol column '{c}'"
      let some D := ds | .error s!"{path}: the symbol column '{c}' and no dictionary"
      let what := s!"{path}: column '{c}'"
      -- the part's own `Enc.WF`; only a nullable part's no-null is decided, by the kernels (`Opt.toArr`)
      let y : Arr .sym _ ← if h : t' = .sym then h ▸ ColB.toArr y what
        else .error s!"{what}: a {repr t'} column part where a symbol column is read"
      pure ((← csvEncs path (← decode what D y)) ++ (← decodeCsv path ds cols es))
    else do pure (es.take s.encs ++ (← decodeCsv path ds cols (es.drop s.encs)))

/-- The table `t : K ⟶ S` as the CSV file `path`, the converse of `readCsvDict`: its header `cols`, then each row's
    key columns and value columns, written from their encodings (`Db.csvWrite`), a symbol column as its texts through
    the database's dictionary `ds` (`decodeCsv`); `K = []`: positions, the value columns only, rows renumbered by their
    order, as `write` drops the key. -/
def writeCsv (ds : Option Dict) (K S : Schema) (cols : Db.CsvCols) (path : String) (t : Tab K.obj S.obj)
    (sep : UInt8 := 44) : IO Unit := do
  let ks ← match K with | [] => pure [] | _ => IO.ofExcept (csvEncs path t.key)
  let es ← IO.ofExcept (decodeCsv path ds cols (ks ++ (← IO.ofExcept (csvEncs path t.val))))
  Db.csvWrite path (← IO.ofExcept ((Db.Csv.symText cols).mapError (s!"{path}: " ++ ·))) sep t.n
    (es.map fun ⟨_, _, k, y⟩ => (k, ColB.enc y))

/-- The table of the run-time definition `x` (IO design B) as an `Except`: its code run closed, as a closed
    definition's is (`Expand.emit`), its error the op's message after `x` (not canonical: a program that wants order
    writes `asc`/`distinct`, decision J). `ofRun` is this lifted to `IO`; the theorem `ofRun_runE` (`Rel.Lang.TableIO`) reads this side. -/
def ofRunE {A B : Obj} (x : String) (r : Rel.Rel A B) : Except String (Tab A B) :=
  (r.runE {}).mapError (s!"{x}: " ++ ·)

/-- `ofRunE` in `IO`. -/
def ofRun {A B : Obj} (x : String) (r : Rel.Rel A B) : IO (Tab A B) :=
  IO.ofExcept (ofRunE x r)

end Rel.Lang.Table
