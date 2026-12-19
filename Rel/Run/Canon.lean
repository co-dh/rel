module

public import Rel.Run.Gather public import Rel.Kernel.Seen

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! Duplicate removal and canonical form as a composition of the five kernels (PLAN 6.14 W2), at the `Tab → Tab`
boundary, on the encoded columns as they are: `kasc` sorts a side's atom columns and answers the permutation `p`,
`kseen` on the sorted columns answers the first row of each run of equal rows, `kgather` reads `p` there, and every
column is `kgather`ed at those rows. No column is decoded or re-encoded between the calls: each kernel's answer is the
next one's argument (`Rel.Verify.kgather_closed` and the other closure laws).

An `arr` side is one `cells` key (`AscKey`) over its payload's columns, gathered by its `lo` and `hi`. An atom column
the kernels do not read (any encoding but `foR`) is the error that names it: those producers move to `foR` in the next package. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- The key columns of an atom column at ownership `o`: its payload, a nullable one coding its nulls first (`kasc`). -/
def ColB.enc : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → Enc
  | false, _, _, x => Arr.enc x
  | true, _, _, x => Opt.enc x
/-- The key columns of a sum side from the view of its columns: its tag, then the left summand's columns, then the right's
(`cx`, `cy`), or the band column alone. `ValsB.cols` and `Lang.PF.cols` share this one reading of `SumCols`. -/
def sumColsOf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    (cx : va n → Except String (List (AscKey × Enc))) (cy : vb n → Except String (List (AscKey × Enc))) :
    SV va vb n bd → Except String (List (AscKey × Enc))
  -- a band column is its own key: `kasc` codes its nulls first (`Asc.nulCodes`), as `Obj.key` puts `inl` first
  | .opt (t := t) _ x => .ok [(.atom t, x.enc)]
  | .gen _ tag x y => do pure ((.atom .u1, tag.enc) :: ((← cx x) ++ (← cy y)))

/-- Whether a cell side's payload `f` is the positions `0 … c-1` (`Enc.isPos`) of at most `2^63` rows, so cell `[lo, hi)`
holds `lo … hi-1`: its `(lo, hi)` decides equality and order (`spanKey_iff`). -/
def Vals.isSpan : {B : Obj} → {c : USize} → Vals B c → Bool
  | .atom .i64, c, f => (Arr.enc f).isPos && decide (c.toNat ≤ 2 ^ 63)
  | _, _, _ => false

/-- The key columns of a cell side over the key columns `fs` of its payload `f`: one `cells` key, or, where every row
is owned and `f` is positions (`Vals.isSpan`), the two long columns `(lo, hi)` with every empty cell `(0, 0)`, which
order the cells as their contents (`Tab.spanKey_iff`): `e = (lo < hi)`, then `lo * e` and `hi * e`, three passes over
the `n` cells and none over the payload. -/
def cellsCols {o : Bool} {B : Obj} (n c : USize) (lo hi : ColB o .i64 n) (f : Vals B c) (fs : List (AscKey × Enc)) :
    Except String (List (AscKey × Enc)) :=
  if !o && Vals.isSpan f then do
    let e ← colMap .lt n (ColB.enc lo) (ColB.enc hi)
    pure [(.atom .i64, ← colMap .mul n (ColB.enc lo) e), (.atom .i64, ← colMap .mul n (ColB.enc hi) e)]
  else pure [(.cells n c (ColB.enc lo) (ColB.enc hi) fs, .pos)]

mutual
/-- The key columns of a side (`AscKey`), in the order of `ValsB.row`'s tuple. An `arr` side is one `cells` key over its
`lo`, `hi` and its payload's columns, row `i` naming cell `i` (`.pos`), so equal codes are equal cells as lists. A
`fix F` side the same over the columns of `F`'s shape rows, without `d`, which they determine. A
`sum` side is its tag, then the left summand's columns, then the right's: a row the tag does not name holds the null
there (`ValsB true`), a constant, so equal codes are equal rows. -/
def ValsB.cols : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Except String (List (AscKey × Enc))
  | _, .atom t, _, x => .ok [(.atom t, ColB.enc x)]
  | _, .prod _ _, _, x => do pure ((← ValsB.cols x.1) ++ (← ValsB.cols x.2))
  | _, .arr _, n, ⟨c, lo, hi, f⟩ => do cellsCols n c lo hi f (← ValsB.cols f)
  -- a set or bag cell is stored ascending by key, so equal codes are equal cells and code order is key order
  | _, .set _, n, ⟨c, lo, hi, f⟩ | _, .bag _, n, ⟨c, lo, hi, f⟩ => do cellsCols n c lo hi f (← ValsB.cols f)
  | _, .nonEmpty _, n, ⟨c, lo, hi, f⟩ | _, .vec _ _, n, ⟨c, lo, hi, f⟩ => do cellsCols n c lo hi f (← ValsB.cols f)
  | _, .sum a b, _, s => sumColsOf (fun x => ValsB.cols (o := true) (A := a) x)
      (fun y => ValsB.cols (o := true) (A := b) y) (ValsB.view s)
  -- no column: every row of `1` is its one value
  | _, .one, _, _ => .ok []
  | _, .fix _, n, ⟨c, lo, hi, _, f⟩ => do pure [(.cells n c (ColB.enc lo) (ColB.enc hi) (← Lang.PF.cols f), .pos)]
/-- The key columns of the shape rows of `F` (`Lang.PF.Cols`). -/
def Lang.PF.cols : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n →
    Except String (List (AscKey × Enc))
  | _, _, .one, _, _ => .ok []
  | _, _, .const _, _, x => ValsB.cols x
  | _, _, .X _, _, _ => .ok []
  | _, _, .sum f g _, _, s => sumColsOf (fun x => Lang.PF.cols (o := true) (F := f) x)
      (fun y => Lang.PF.cols (o := true) (F := g) y) (scView _ s)
  | _, _, .prod _ _ _, _, x => do pure ((← Lang.PF.cols x.1) ++ (← Lang.PF.cols x.2))
end

/-- **`Vals.nub` past its guard**: `kasc` over its atom columns (sorted columns `vs`, permutation
`p`), `kseen` over the sorted columns (the first row of each run of equal rows, `k` of them, ascending), `kgather` of
`p` at those rows (each run's first input row), and `x` gathered there. Rows are equal where their order codes are
(`kasc`'s equality). -/
def Vals.nubAsc {A : Obj} {n : USize} (x : Vals A n) : Except String ((m : USize) × Vals A m) := do
  -- `kseen`'s groups are compared signed (`kseen_count_max`): from `2^63` rows on the count is not read
  if 2 ^ 63 ≤ n.toNat then throw s!"nub: {n} rows at or past 2^63"
  let es ← ValsB.cols x
  let (vs, p) ← kasc n es
  let (k, _, f) ← kseen n ((es.map (·.1)).zip vs)
  let ix ← kgather k.toUSize f n p
  (⟨k.toUSize, ·⟩) <$> ValsB.gather k.toUSize ix x

/-- **The side `x` without duplicate rows, ascending**: `x` gathered at the first row of each run of equal rows
(`kseen`'s firsts) when its rows are in `kasc` order already, else `Vals.nubAsc`, which sorts first. -/
def Vals.nub {A : Obj} {n : USize} (x : Vals A n) : Except String ((m : USize) × Vals A m) := do
  if 2 ^ 63 ≤ n.toNat then throw s!"nub: {n} rows at or past 2^63"
  let es ← ValsB.cols x
  -- `kseen` on the unsorted rows answers exactly when they are in `kasc` order; its error (rows out of order, or an
  -- unread column) goes to `nubAsc`, whose `ascCol` reads every column again and so re-raises a column error
  match kseen n es with
  | .ok (k, _, f) => (⟨k.toUSize, ·⟩) <$> ValsB.gather k.toUSize f x
  | .error _ => Vals.nubAsc x

namespace Tab
variable {k v : Obj}

/-- **`R` in canonical form**: `Vals.nub` of the pair side `k × v`, whose columns are the key's and the value's. -/
def canon (R : Tab k v) : Except String (Tab k v) :=
  (fun y => ⟨y.1, y.2.1, y.2.2⟩) <$> Vals.nub (A := .prod k v) (R.key, R.val)

/-- **`r` is canonical** (decision U): its rows strictly ascend by `(key, val)` in `Obj.lt`, so sorted and
duplicate-free. A predicate on rows, not on the encoding, so a row map that keeps the order keeps it; a consumer that
would `canon` its input has an `…Of` form taking such an `r` (`lamOf`), so no kernel runs on a table known canonical. -/
def Canonical (r : Tab k v) : Prop :=
  ∀ j j' : Fin r.n.toNat, j.1 < j'.1 → (Obj.prod k v).lt (r.key.row j, r.val.row j) (r.key.row j', r.val.row j')

/-- **A `canon` answer's atom value column is `foR`**: `kgather`'s answer (`kgather_foR`), never a frame's `.pos`. -/
theorem canon_val_foR {t : QAtomicType} {R T : Tab k (.atom t)} (h : R.canon = .ok T) :
    ∃ md pk, Arr.enc T.val = .foR md pk := by
  simp only [Tab.canon, Vals.nub, Vals.nubAsc, bind, Except.bind, Functor.map, Except.map, pure, Except.pure] at h
  split at h; · cases h
  rename_i hv; cases h
  repeat' (split at hv <;> try (cases hv; done))
  -- both branches end in `ValsB.gather`, whose atom column is `kgather`'s answer
  all_goals
    rename_i hg; cases hv
    simp only [ValsB.gather, ColB.gather, Arr.gather, bind, Except.bind, pure, Except.pure] at hg
    repeat' (split at hg <;> try (cases hg; done))
    cases hg; rename_i ha
    split at ha
    · rename_i hk; cases ha; exact kgather_foR hk
    · cases ha

/-- **The range of `R`**, `𝟙 ∩ R° ≫ R°°`: the value side without duplicates (`Vals.nub`), each row paired with
itself. -/
def ran (R : Tab k v) : Except String (Tab v v) := (fun y => ⟨y.1, y.2, y.2⟩) <$> Vals.nub R.val

/-- **The domain of `R`**, `𝟙 ∩ R ≫ R°`: the key side without duplicates, each row paired with itself. -/
def dom (R : Tab k v) : Except String (Tab k k) := (fun y => ⟨y.1, y.2, y.2⟩) <$> Vals.nub R.key

end Tab

end Rel
