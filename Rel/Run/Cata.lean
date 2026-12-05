module

public import Rel.Run.Fix
public import Rel.Run.Alpha
public import Rel.Run.Struct
public import Rel.Run.Lang.Lazy

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The level loop of `⦇h⦈` at a `fix F` (architecture §8.7.1): the nodes of the trees in demand, one round per depth
from the deepest up, each round one pass of `Tab` operators on the nodes of that level (`step`). The round count is the
tree's depth plus one; no round reads `p` or joins the nodes with themselves. -/

namespace Rel

/-- **The rounds of a tree fold**, `n` levels: the values `V` of the nodes of the levels below `n`, then round `n - 1`
(`step`, given its level) adds those of level `n - 1`; the rounds go deepest first, so the root's level runs last. `V` has
its payload cut (`Tab.pack`) after each round, as `foldRounds`'s `P`. -/
def Tab.cataRounds {K V : Obj} (step : Nat → Tab K V → Except String (Tab K V)) : Nat → Tab K V →
    Except String (Tab K V)
  | 0, V => pure V
  | n + 1, V => do Tab.cataRounds step n (← (← step n V).pack)

open Rel.Kernel Rel.Verify

/-- **The `X` places of each shape row** (`Lang.PF.Sh`'s count, as words): `1` at `X`, `0` at `1` and a constant, the
sum of the two at a product, and at a sum the count of the summand its tag names, `a + t·(b − a)` per row (the other
summand's row holds a filler, which the tag drops). A band sum `f + g` (`Obj.band`) has no tag: its null row is `inl`,
so it counts `f`'s places, `1` at the null where `f` is `X` and `0` where `f` is `1`. Read off the tag and band columns
only, never decoded (`Lang.PF.rowsImpl` decodes). -/
def Lang.PF.nX : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → Except String Enc
  | _, _, .one, n, _ => colConst n 0
  | _, _, .const _, n, _ => colConst n 0
  | _, _, .X _, n, _ => colConst n 1
  | _, _, .sum f _ _, n, s => match scView _ s with
    | .opt (t := t) _ x => match f with
      | .X _ => do pure (← kscan .null false t .i64 n Option.none [(n, x.enc)] [] []).1
      | _ => colConst n 0
    | .gen _ tag x y => do
      let a ← Lang.PF.nX x
      let w ← colMap .first n tag.enc tag.enc .i64 .u1 [] [(.add, 0)]
      colMap .add n a (← colMap .mul n w (← colMap .sub n (← Lang.PF.nX y) a))
  | _, _, .prod _ _ _, n, x => do colMap .add n (← Lang.PF.nX x.1) (← Lang.PF.nX x.2)

/-- `Lang.PF.nX`'s words are a plain `i64` column (`nX_spec` states their values): `colMap` of null-free columns by
`add`/`sub`/`mul`, a constant, or `kscan .null`, whose output has no null. -/
theorem Lang.PF.nX_closed : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (c : Lang.PF.Cols o F n) → {e : Enc} →
    Lang.PF.nX c = .ok e → Enc.WF .i64 n e ∧ hasNul e = false
  | _, _, .one, n, _, e, h => colConst_plain h
  | _, _, .const _, n, _, e, h => colConst_plain h
  | _, _, .X _, n, _, e, h => colConst_plain h
  | _, _, .prod f g _, n, x, e, h => by
    simp only [Lang.PF.nX, bind, Except.bind_eq_ok'] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have na := (Lang.PF.nX_closed x.1 ha).2
    have nb := (Lang.PF.nX_closed x.2 hb).2
    exact (colMap_closed (by lockstep) h).2
  | _, _, .sum f g _, n, s, e, h => by
    rcases hv : scView _ s with ⟨hh, x⟩ | ⟨hh, tag, x, y⟩
    · cases f with
      | X _ =>
        simp only [Lang.PF.nX, hv, bind, Except.bind_eq_ok', pure, Except.pure] at h
        obtain ⟨r, hr, hre⟩ := h
        cases hre
        exact (kscan_closed (by simp [kscanStream]) (Or.inl (by decide)) hr).2
      | one | const _ =>
        simp only [Lang.PF.nX, hv] at h
        exact colConst_plain h
      | sum _ _ _ => exact nomatch (Obj.band_some hh).1
      | prod _ _ _ => exact nomatch (Obj.band_some hh).1
    · simp only [Lang.PF.nX, hv, bind, Except.bind_eq_ok'] at h
      obtain ⟨a, ha, w, hw, d₀, hd₀, d, hd, m, hm, h⟩ := h
      have na := (Lang.PF.nX_closed x ha).2
      have nb := (Lang.PF.nX_closed y hd₀).2
      have nw : hasNul w = false := (colMap_closed (by lockstep) hw (Or.inl (by decide))).2.2
      have nd : hasNul d = false := (colMap_closed (by lockstep) hd).2.2
      have nm : hasNul m = false := (colMap_closed (by lockstep) hm).2.2
      exact (colMap_closed (by lockstep) h).2

/-- **The child counts of a `fix F` payload**: row `i` the number of `X` places of shape row `i` (`Lang.PF.nX`), the
number of subtrees the shape row has in the preorder layout. -/
def Lang.PF.childCount {F : Lang.PF Obj true} {m : USize} (c : Lang.PF.Cols false F m) : Except String (Arr .i64 m) :=
  match h : Lang.PF.nX c with
  | .ok e => .ok (Arr.mk e (Lang.PF.nX_closed c h).1 (Lang.PF.nX_closed c h).2)
  | .error s => .error s

/-- `fix(1 + X)`, the naturals. -/
abbrev Nat1 : Lang.PF Obj true := .sum .one (.X 0) rfl

-- `Bin`'s shape rows leaf, node, leaf, node: `0, 2, 0, 2`; `Nat1`'s zero, succ, succ: `0, 1, 1`
#guard match Lang.PF.childCount (F := Bin) (m := 4) (Arr.bools 4 (· % 2 == 1), (), ((), ())) with
  | .ok c => (List.finRange (4 : USize).toNat).map (fun i => (c.get i).toInt) == [0, 2, 0, 2]
  | .error _ => false
#guard match Lang.PF.childCount (F := Nat1) (m := 3) (Arr.bools 3 (· ≥ 1), (), ()) with
  | .ok c => (List.finRange (3 : USize).toNat).map (fun i => (c.get i).toInt) == [0, 1, 1]
  | .error _ => false


/-- `fix(X + i64)`: a band sum, the null `inl` the `X` summand. -/
abbrev XA : Lang.PF Obj true := .sum (.X 0) (.const (.atom .i64)) rfl

-- all-null band rows are `inl` (one place each), all-value rows `inr` (none)
#guard match Opt.nuls .i64 3 with
  | .ok x => match Lang.PF.childCount (F := XA) (m := 3) x with
    | .ok c => (List.finRange (3 : USize).toNat).map (fun i => (c.get i).toInt) == [1, 1, 1]
    | .error _ => false
  | .error _ => false
#guard match Lang.PF.childCount (F := XA) (m := 3) (Opt.ofArr (Arr.ofFn .i64 3 fun _ => 5)) with
  | .ok c => (List.finRange (3 : USize).toNat).map (fun i => (c.get i).toInt) == [0, 0, 0]
  | .error _ => false

/-! ### `rollF`: the inverse of `Lang.PF.unroll` on columns (architecture §8.7.1)

A level of the fold holds `n` shape rows of `F` (`Lang.PF.Cols`, no value at an `X` place) and the `k` values of the
children, row after row, each row's in the order of its `X` places. `rollF` puts them back into the column of `F(B)`:
row `i` takes the next `Sh.2` (its shape) values (`Lang.PF.join`). The first child of row `i` is the prefix sum of the
counts below it; a summand reads its children at that offset on the rows its tag gives it, and at `k` on the others, the
row `k` of the children being one null row appended (`ValsB.concat`), so an unowned row gathers a null. -/

/-- `G` is the place `X` itself. -/
def Lang.PF.isX : {b : Bool} → Lang.PF Obj b → Bool
  | _, .X _ => true
  | _, _ => false

/-- **`F(B)` from the shape columns `S` and the children `C`**: row `i` of `G` takes, at the first child index `ix[i]`,
the values of its `X` places from `C` (`Bt`: `C` and one null row, the index `k` of an unowned row). A product reads its
second factor after the first's count (`min` with `k` keeps an unowned row at `k`), a sum its summands at `ix` where the
tag selects them and at `k` elsewhere (`ix + tag·(k - ix)`, `k - tag·(k - ix)`). Where `F(B)`'s sum is a band `1 + t`
(`B = t`) the column is the right summand's, null where the tag is `false`. -/
def Lang.PF.rollGo {B : Obj} {k : USize} (C : ValsB false B k) (Bt : ValsB true B (k + 1)) :
    {o b : Bool} → (G : Lang.PF Obj b) → {n : USize} → Enc → Lang.PF.Cols o G n →
    Except String (ValsB o (G.app fun _ => B) n)
  | _, _, .one, _, _, _ => pure ()
  | _, _, .const _, _, _, x => pure x
  | false, _, .X _, n, ix, _ => ValsB.gather n ix C
  | true, _, .X _, n, ix, _ => ValsB.gather n ix Bt
  | _, _, .prod f g _, n, ix, x => do
    let ix₂ ← colMap .min n (← colMap .add n ix (← Lang.PF.nX x.1)) (← colConst n k.toUInt64)
    pure (← Lang.PF.rollGo C Bt f ix x.1, ← Lang.PF.rollGo C Bt g ix₂ x.2)
  | _, _, .sum f g _, n, ix, s => match scView _ s with
    | .opt (t := t) _ x => do
      if f.isX then throw "rollF: a sum X + t with a band column has no count of X places (nulls are not read as a count)"
      match h : Obj.band (f.app fun _ => B) (g.app fun _ => B) with
      | .some t' => if ht : t = t' then pure (ValsB.ofOpt h (ht ▸ x)) else throw "rollF: the band atoms differ"
      | .none => throw "rollF: a band at F(1) and none at F(B)"
    | .gen _ tag x y => do
      let kk ← colConst n k.toUInt64
      let td ← colMap .mul n (← colMap .sub n kk ix) tag.enc
      let r₁ ← Lang.PF.rollGo C Bt f (← colMap .add n ix td) x
      let r₂ ← Lang.PF.rollGo C Bt g (← colMap .sub n kk td) y
      match h : Obj.band (f.app fun _ => B) (g.app fun _ => B) with
      | .none => pure (ValsB.ofGen h tag r₁ r₂)
      | .some t => match ValsB.asOpt t r₂ with
        | .some b => pure (ValsB.ofOpt h b)
        | .none => throw "rollF: a band at F(B) whose right summand is no atom column"

/-- **`rollF`**: the `n` rows of `F(B)` from their shape columns `S` and the `k` children `C` in child order
(`Lang.PF.unroll`'s inverse). The counts' prefix sums give each row's first child; they must total `k`. -/
def Tab.rollF {B : Obj} {b : Bool} {F : Lang.PF Obj b} {n k : USize} (S : Lang.PF.Cols false F n) (C : Vals B k) :
    Except String (Vals (F.app fun _ => B) n) := do
  if 2 ^ 63 ≤ n.toNat + k.toNat + 1 then throw s!"rollF: {n} rows and {k} children past 2^63"
  let c ← Lang.PF.nX S
  match hP : colPrefix .add n c with
  | .error e => throw e
  | .ok P =>
    let tot ← lastCount n P (colPrefix_closed hP).2.1 (colPrefix_closed hP).2.2
    if tot ≠ k.toNat then throw s!"rollF: the shapes have {tot} X places, {k} children given"
    let Bt ← ValsB.concat (k + 1) (Vals.lift C) (← Vals.zeros B 1)
    Lang.PF.rollGo C Bt F (← colMap .sub n P c) S


/-- Two rows of `Nat1(fix Nat1)`: `inl ()` and `inr` of the tree `inr inl` stored at depth `d₀`. -/
def nat1X (d₀ : UInt64) : Vals (Nat1.app fun _ => .fix Nat1) 2 :=
  ValsB.ofGen (a := .one) (b := .fix Nat1) rfl (Arr.bools 2 (· == 1)) ()
    ⟨1, Opt.ofArr (Arr.ofFn .i64 2 fun _ => 0), Opt.ofArr (Arr.ofFn .i64 2 fun j => j.1.toUInt64),
      Arr.ofFn .i64 1 fun _ => d₀, (Arr.bools 1 fun _ => false, (), ())⟩

/-- The one child of `nat1X`: the tree `inl ()`. -/
def nat1K : Vals (.fix Nat1) 1 := ⟨1, Arr.ofFn .i64 1 fun _ => 0, Arr.ofFn .i64 1 fun _ => 1,
  Arr.ofFn .i64 1 fun _ => 0, (Arr.bools 1 fun _ => false, (), ())⟩

/-- The two children of `binX`: the leaf `inl ()` twice, over one shape row. -/
def binK : Vals (.fix Bin) 2 := ⟨1, Arr.ofFn .i64 2 fun _ => 0, Arr.ofFn .i64 2 fun _ => 1,
  Arr.ofFn .i64 1 fun _ => 0, (Arr.bools 1 fun _ => false, (), ((), ()))⟩

-- `unroll` then `rollF` rebuilds the rows: the trees `α` makes of the rolled rows are those of the input
#guard (do
    let (r, _) ← Lang.PF.unroll Nat1 Nat1 (nat1X 5)
    let T ← Tab.alpha (← Tab.rollF (B := .fix Nat1) (Lang.PF.ofV r) nat1K)
    let T₀ ← Tab.alpha (nat1X 5)
    pure (T.n == 2 && T.toList.map (·.2.1) == T₀.toList.map (·.2.1) &&
      T.toList.map (·.2.1) == [[.inl ()], [.inr (), .inl ()]]) : Except String Bool) matches .ok true
#guard (do
    let (r, _) ← Lang.PF.unroll Bin Bin (binX 7 3)
    let T ← Tab.alpha (← Tab.rollF (B := .fix Bin) (Lang.PF.ofV r) binK)
    let T₀ ← Tab.alpha (binX 7 3)
    pure (T.n == 2 && T.toList.map (·.2.1) == T₀.toList.map (·.2.1) &&
      T.toList.map (·.2.1) == [[.inl ()], [.inr ((), ()), .inl (), .inl ()]]) : Except String Bool) matches .ok true
-- the shapes count 3 `X` places, 2 children given
#guard (do
    let (r, _) ← Lang.PF.unroll Bin Bin (binX 7 3)
    Tab.rollF (B := .fix Bin) (Lang.PF.ofV r) (⟨1, Arr.ofFn .i64 1 fun _ => 0, Arr.ofFn .i64 1 fun _ => 1,
      Arr.ofFn .i64 1 fun _ => 0, (Arr.bools 1 fun _ => false, (), ((), ()))⟩ : Vals (.fix Bin) 1) : Except String _) matches .error _

/-! ### `levels`: steps 1-2 of the level run (architecture §8.7.1)

The nodes of the demanded cells, laid out by relative depth. Node rows come from the cells' widths (`expand`) and are
sorted stably by relative depth (`kasc`), so a level lists its nodes cell after cell, each cell in preorder; `kseen` gives
the level bounds. In that order the children of a level's `j`-th node are the next level's rows `[s j, s j + m j)`, `m`
the node's child count (`Lang.PF.nX` of its shape row) and `s` the prefix sum of `m` within the level: no `p`, no join. -/

/-- The nodes of the demanded cells in level order, `T` rows: `row` the payload row of each node, `nlev` the number of
levels, `lev` each node's level (words), `first` each level's first node (words), `m` each node's child count and `s`
the sum of `m` over the nodes before it in its level. -/
structure Levels where
  T : USize
  row : Enc
  nlev : Nat
  lev : Enc
  first : Arr .i64 nlev.toUSize
  m : Enc
  s : Enc

/-- `kseen`'s first rows are a plain `i64` column of `k` words (`kseen_ok`, `wordsFoR_closed`): `k ≤ n` fits a `USize`. -/
theorem kseen_first {n : USize} {es : List (AscKey × Enc)} {k : Nat} {g f : Enc} (h : kseen n es = .ok (k, g, f)) :
    Enc.Valid k.toUSize f ∧ Enc.WF .i64 k.toUSize f ∧ hasNul f = false := by
  obtain ⟨hk, -, rfl⟩ := kseen_ok h
  have hkn : k ≤ n.toNat := by rw [hk]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have := n.toNat_lt_size
  have hs : k.toUSize.toNat = ((firstsOf (seenKey n es) n.toNat).map Nat.toUInt64).toArray.size := by
    rw [List.size_toArray, List.length_map, ← hk]; exact USize.toNat_ofNat_of_lt' (by omega)
  exact ⟨(wordsFoR_closed _ hs).1, (wordsFoR_closed _ hs).2.2 (by decide) (fun h => absurd h (by decide)),
    hasNul_wordsFoR _⟩

/-- **`levels`** of the `n` cells of a `fix F` column (`Levels`). -/
def Tab.levels {F : Lang.PF Obj true} {n : USize} (X : Vals (.fix F) n) : Except String Levels :=
  match X with
  | ⟨m, lo, hi, d, S⟩ => do
    let (T, G, u) ← expand n (← colMap .sub n hi.enc lo.enc)
    let b ← kgather T G n lo.enc
    let r ← colMap .add T b u
    let dn ← colMap .sub T (← kgather T r m d.enc) (← kgather T b m d.enc)
    match ← kasc T [(.atom .i64, dn)] with
    | ([dv], p) =>
      match hk : kseen T [(.atom .i64, dv)] with
      | .error e => .error e
      | .ok (k, g, f) => do
        let r' ← kgather T p T r
        let c ← kgather T r' m (← Lang.PF.nX S)
        let e ← colMap .sub T (← colPrefix .add T c) c
        let s ← colMap .sub T e (← kgather T g k.toUSize (← kgather k.toUSize f T e))
        pure ⟨T, r', k, g, Arr.mk f (kseen_first hk).2.1 (kseen_first hk).2.2, c, s⟩
    | (vs, _) => throw s!"levels: kasc returned {vs.length} columns for one key"

/-- `a + f 0 + … + f (k - 1)`, a loop (the proofs' `List.range` sum would allocate the list). -/
def sumBelow (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => sumBelow f k (a + f k)

/-- **The sizes the level run's proofs need**: the cell count `n`, the payload size `m` and the sum of the cell widths below
`2^63` (`Vals.WF` bounds none of them as a `Nat`); a larger input throws, so no run reads a wrapped `USize`. -/
def Tab.cataSizes {F : Lang.PF Obj true} {n : USize} (X : Vals (.fix F) n) : Except String Unit :=
  match X with
  | ⟨m, lo, hi, _, _⟩ =>
    let los := ColB.rowsImpl (o := false) lo; let his := ColB.rowsImpl (o := false) hi
    let w := sumBelow (fun i => ((his[i]?.getD 0).toInt.toNat - (los[i]?.getD 0).toInt.toNat)) n.toNat 0
    if 2 ^ 63 ≤ n.toNat ∨ 2 ^ 63 ≤ m.toNat ∨ 2 ^ 63 ≤ w then
      throw s!"cata: {n} cells, {m} payload rows, {w} node rows: past 2^63"
    else pure ()

/-- Nodes `N L L` and `N N L L L` (preorder, depths `0 1 1`, `0 1 2 2 1`): cell 0 the whole tree, cell 1 its first
subtree. -/
def binT : Vals (.fix Bin) 2 := ⟨5, Arr.ofFn .i64 2 fun j => if j.1 = 0 then 0 else 1,
  Arr.ofFn .i64 2 fun j => if j.1 = 0 then 5 else 4,
  Arr.ofFn .i64 5 fun j => #[0, 1, 2, 2, 1][j.1]?.getD 0,
  (Arr.bools 5 (· < 2), (), ((), ()))⟩

-- level 0: both roots, level 1: their children, cell 0 then cell 1, level 2: cell 0's two leaves
#guard match Tab.levels binT with
  | .ok L => let l (e : Enc) (k : USize) := (Enc.raw .i64 k e).toList.map (·.toNat)
    L.T == 8 && L.nlev == 3 && l L.row 8 == [0, 1, 1, 4, 2, 3, 2, 3] && l L.lev 8 == [0, 0, 1, 1, 1, 1, 2, 2] &&
    l L.first.enc 3 == [0, 2, 6] && l L.m 8 == [2, 2, 2, 0, 0, 0, 0, 0] && l L.s 8 == [0, 2, 0, 2, 2, 2, 0, 0]
  | .error _ => false

/-! ### `α°` at any `F` (FIXF-R1)

The children of each root are the node rows of its cell one level below it (`d − d[lo] = 1`, `WFOn`'s depth clause);
each ends at the next such row of its cell, else at the cell's end. In node rows (`expand`'s layout, as `Tab.levels`)
cells are disjoint, so that end is the `min` of the next child start and the cell's end. The children are one `fix F`
column over the same payload, and `rollF` puts them at the `X` places of the root shape rows. -/

/-- **`α°` on the trees `X`, any number of `X` places per shape row**: row `i` the root shape row of `X[i]` with the
subtrees of its children at its `X` places. -/
def Vals.alphaConvK {F : Lang.PF Obj true} {n : USize} (X : Vals (.fix F) n) :
    Except String (Vals (F.app fun _ => .fix F) n) :=
  match X with
  | ⟨m, lo, hi, d, f⟩ => do
    -- `n`, `m` and the node count below `2^63` (as `Tab.cata`): `expand`'s count is read after the sum may wrap
    Tab.cataSizes (⟨m, lo, hi, d, f⟩ : Vals (.fix F) n)
    let w ← colMap .sub n hi.enc lo.enc
    let (T, G, u) ← expand n w
    if 2 ^ 63 ≤ T.toNat + 1 then throw s!"α°: {T} node rows past 2^63"
    -- each node row's payload row `r` and relative depth `dn` (the first lines of `Tab.levels`)
    let b ← kgather T G n lo.enc
    let r ← colArr .add T b u
    let dn ← colMap .sub T (← kgather T r.enc m d.enc) (← kgather T b m d.enc)
    let (K, ws) ← whereCol T (← colMap .first T dn dn .i64 .i64 [] [(.eq, 1)])
    -- `rollF`'s rows of up to `F.places` children are read as words (`Tab.rollF_wf`'s `hpl`), as in `Tab.cata`
    if 2 ^ 63 ≤ F.places + K.toNat then throw s!"α°: {K} children of {F.places} places past 2^63"
    -- the next child start (`T` past the last) and the end of the child's cell, in node rows
    let nxt ← kgather K (← shiftCol K 1) (K + 1) (← kscatter .last K .pos ws (K + 1) T.toUInt64)
    let en ← colMap .min K nxt (← kgather K ws T (← kgather T G n (← colPrefix .add n w)))
    let clo ← Arr.gather K ws r
    let chi ← colArr .add K clo.enc (← colMap .sub K en ws)
    let C : Vals (.fix F) K := ⟨m, clo, chi, d, f⟩
    Tab.rollF (B := .fix F) (Lang.PF.ofV (← ValsB.gather n lo.enc (Lang.PF.toV f))) C

-- `binT`: cell 0 `N N L L L` has children `[1, 4)` and `[4, 5)`, cell 1 `N L L` two leaves; `α` takes each row back
#guard (do
    let U ← Tab.alpha (← Vals.alphaConvK binT)
    let l := U.toList.map (·.2.1)
    pure (U.n == 2 && l.contains [.inr ((), ()), .inr ((), ()), .inl (), .inl (), .inl ()] &&
      l.contains [.inr ((), ()), .inl (), .inl ()]) : Except String Bool) matches .ok true
-- two leaves: no children (`K = 0`)
#guard (do
    let U ← Tab.alpha (← Vals.alphaConvK binK)
    pure (U.toList.map (·.2.1) == [[.inl ()]]) : Except String Bool) matches .ok true
-- one place per row: as `Vals.alphaConv` (`natX`, `0, 1, 2`)
#guard (do
    let U ← Tab.alpha (← Vals.alphaConvK natX)
    pure (U.toList.map (·.2.1) == [[.inl ()], [.inr (), .inl ()], [.inr (), .inr (), .inl ()]]) :
      Except String Bool) matches .ok true

/-- **`α°` on the trees `X`**: `Vals.alphaConv1` (the one child is `[lo + 1, hi)`) when each shape row has at most one
`X` place, else `Vals.alphaConvK` (children found by depth), whose proof reads its words as 64-bit. -/
def Vals.alphaConv {F : Lang.PF Obj true} {n : USize} (X : Vals (.fix F) n) :
    Except String (Vals (F.app fun _ => .fix F) n) :=
  if F.places ≤ 1 then Vals.alphaConv1 X
  else if System.Platform.numBits = 64 then Vals.alphaConvK X
  else throw s!"α°: F with {F.places} X places per row needs Vals.alphaConvK, which runs on 64-bit platforms only"

/-- **`X ≫ α°`** as a table: the graph of `α°` on the trees `X`, then `canon`. -/
def Tab.alphaConv {F : Lang.PF Obj true} {n : USize} (X : Vals (.fix F) n) :
    Except String (Tab (.fix F) (F.app fun _ => .fix F)) := do
  Tab.canon ⟨n, X, ← Vals.alphaConv X⟩

-- `α°` of `0, 1, 2` is `inl ()`, `inr 0`, `inr 1`, and `α` takes each back to its tree
#guard match Tab.alphaConv natX with
  | .ok T => T.n == 3 && T.treeCheck matches .ok () &&
      (T.toList.map fun p => match p.2 with | .inl _ => none | .inr t => some t.1) ==
        [none, some [.inl ()], some [.inr (), .inl ()]] &&
      match Tab.alpha T.val with
      | .ok U => U.treeCheck matches .ok () &&
          (U.toList.map (·.2.1)) == [[.inl ()], [.inr (), .inl ()], [.inr (), .inr (), .inl ()]]
      | .error _ => false
  | .error _ => false
-- two places: `binT`'s two trees come back as two rows
#guard (do pure ((← Tab.alphaConv binT).n == 2) : Except String Bool) matches .ok true

/-! ### Level slicing and the function path of a round (architecture §8.7.1, step 3)

Level `l` is the sorted rows `[first[l], first[l+1])` (`first[nlev] = T`). A round reads the shape rows of its nodes
(`levelShapes`), rolls them with the values of the next level (`rollF`: those are the children of the level's nodes in
order, so the state `V` holds one level, keyed by node number within it) and applies `h`. -/

/-- The shape columns of the sorted rows `[a, a + c)`: `L.row` gathered there, then `S` gathered at those payload rows
(`Lang.PF.toV`, `Lang.PF.ofV`, as `Vals.alphaConv`). -/
def Tab.levelShapes {F : Lang.PF Obj true} {m : USize} (S : Lang.PF.Cols false F m) (L : Levels) (a c : USize) :
    Except String (Lang.PF.Cols false F c) := do
  let p ← Arr.pos c
  let ix ← colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)]
  let r ← kgather c ix L.T L.row
  pure (Lang.PF.ofV (← ValsB.gather c r (Lang.PF.toV S)))

/-- Word `i` of `f` as an unsigned, `0` past its end. -/
def Arr.word {n : USize} (f : Arr .i64 n) (i : Nat) : Except String UInt64 :=
  if h : i < n.toNat then Int64.toUInt64 <$> f.read ⟨i, h⟩ else pure 0

/-- Level `l`: its first sorted row `a`, its node count `c` and the first row `a'` of level `l + 1`. These are the
`nlev` control words of `first`, not columns. -/
def Levels.bounds (L : Levels) (l : Nat) : Except String (USize × USize × USize) := do
  if L.nlev ≤ l then throw s!"cata: level {l} of {L.nlev}"
  let a := (← L.first.word l).toUSize
  let a' ← if l + 1 < L.nlev then (·.toUSize) <$> L.first.word (l + 1) else pure L.T
  if a' < a then throw s!"cata: level {l} starts at row {a}, past the next level's {a'}"
  pure (a, a' - a, a')

/-- **One round of the function path**: the values of level `l`'s nodes from `V`, those of level `l + 1` (the children,
in the order `rollF` reads them). `h` takes the rolled rows `F(B)` keyed by node number and answers `B`; a node with no
image or with two is the error naming the level. -/
def Tab.cataFnStep {F : Lang.PF Obj true} {n : USize} {B : Obj} (X : Vals (.fix F) n) (L : Levels)
    (h : Tab (.atom .i64) (F.app fun _ => B) → Except String (Tab (.atom .i64) B))
    (l : Nat) (V : Tab (.atom .i64) B) : Except String (Tab (.atom .i64) B) :=
  match X with
  | ⟨_, _, _, _, S⟩ => do
    let (a, c, _) ← L.bounds l
    let R ← Tab.rollF (B := B) (← Tab.levelShapes S L a c) V.val
    let T ← h ⟨c, ← Arr.pos c, R⟩
    let bad := s!"cata: level {l} has {c} nodes, h gave {T.n} rows: a node has no image or two"
    if T.n ≠ c then throw bad
    -- `T.n = c` rows keyed by `0 … c - 1` in order: every node has one image (keys read as words, not as bits)
    let (nb, _) ← whereCol T.n (← colMap .ne T.n T.key.enc (← Arr.pos T.n).enc)
    if nb ≠ 0 then throw bad else pure T

/-- Naturals `0, 1, 2` have trees of 1, 2, 3 nodes: levels of 3, 2, 1 nodes; `h` answers `7` at every node. -/
def seven (R : Tab (.atom .i64) (NatF.app fun _ => .atom .i64)) : Except String (Tab (.atom .i64) (.atom .i64)) :=
  pure ⟨R.n, R.key, Arr.ofFn .i64 R.n fun _ => 7⟩

def emptyI : Tab (.atom .i64) (.atom .i64) := ⟨0, Arr.ofFn .i64 0 fun _ => 0, Arr.ofFn .i64 0 fun _ => 0⟩

#guard (do
    let L ← Tab.levels natX
    let r ← Tab.cataRounds (Tab.cataFnStep natX L seven) L.nlev emptyI
    pure (r.n == 3 && r.toList == [(0, 7), (1, 7), (2, 7)]) : Except String Bool) matches .ok true
-- the deepest level has no children: round `nlev - 1` over a state of one row counts one child too many
#guard (do
    let L ← Tab.levels natX
    Tab.cataRounds (Tab.cataFnStep natX L seven) L.nlev (Tab.mk 1 (Arr.ofFn .i64 1 fun _ => 0) (Arr.ofFn .i64 1 fun _ => 0))
  : Except String _) matches .error _
-- `h` that drops the odd node: the node count differs
#guard (do
    let L ← Tab.levels natX
    Tab.cataRounds (Tab.cataFnStep natX L fun _ => pure ⟨0, Arr.ofFn .i64 0 fun _ => 0, Arr.ofFn .i64 0 fun _ => 0⟩) L.nlev emptyI
  : Except String _) matches .error _

/-- **One round of the relation path**, `F` with at most one `X` place per shape row: `W` holds the rows `(node, w)` of
the levels above `l` keyed by sorted node number, and the round adds level `l`'s. Node `q` with one child joins its child
key `first[l+1] + s q` with `W` by `Tab.comp`, so a child with no image or two gives no row or two (`h` partial or
multi-valued is no error); a leaf has no child. The rolled rows `F(B)` are composed with `h`, keyed `first[l] + q`, and
joined to `W` by `∪`. -/
def Tab.cataRelStep {F : Lang.PF Obj true} {n : USize} {B : Obj} (X : Vals (.fix F) n) (L : Levels)
    (h : Rel (F.app fun _ => B) B) (l : Nat) (W : Tab (.atom .i64) B) : Except String (Tab (.atom .i64) B) :=
  match X with
  | ⟨_, _, _, _, S⟩ => do
    let (a, c, a') ← L.bounds l
    let p ← Arr.pos c
    let ix ← colMap .first c p.enc p.enc .i64 .i64 [] [(.add, a.toUInt64)]
    let ms ← kgather c ix L.T L.m
    let sl ← kgather c ix L.T L.s
    let on (k : UInt64) (op : Op) := do whereArr c (← colMap op c ms (← colConst c k))
    let ⟨big, pb⟩ ← on 1 .gt
    if big ≠ 0 then
      -- the first wide row's count: the message names one wide row, not the maximum, so no whole-column decode.
      -- `L.m` is any `Enc` of a `Levels`, so its rows' no-null is no fact here: `Opt.toArr` tests it on this error path.
      let ma ← match hms : kgather c ix L.T L.m with
        | .ok o => Opt.toArr (Opt.mk o ((kgather_closed hms).2.2 (by decide) (by decide))) "cata shape rows"
        | .error e => throw e
      let places ← ma.word (← pb.word 0).toNat
      throw s!"cata: a shape row of F has {places} X places; the relation path joins one child per row (see Vals.alphaConv)"
    let Sl ← Tab.levelShapes S L a c
    -- the leaves: shape rows with no child, rolled over no values
    let ⟨nl, pl⟩ ← on 0 .eq
    let none0 ← ValsB.gather 0 (← colConst 0 0) W.val
    let TL : Tab (.atom .i64) (F.app fun _ => B) :=
      ⟨nl, pl, ← Tab.rollF (B := B) (Lang.PF.ofV (← ValsB.gather nl pl.enc (Lang.PF.toV Sl))) none0⟩
    -- the nodes with one child: `(q, child key)` composed with `W` gives `(q, w)`, one row per image of the child
    let ⟨nu, pu⟩ ← on 1 .eq
    let ck ← colArr .add nu (← kgather nu pu.enc c sl) (← colConst nu a'.toUInt64)
    let P ← Tab.comp (⟨nu, pu, ck⟩ : Tab (.atom .i64) (.atom .i64)) W
    -- `rollF` reads `places + P.n` words as `Int64`s; `W` multi-valued makes `P.n` unbounded by the level's size
    if 2 ^ 63 ≤ F.places + P.n.toNat then throw s!"cata: {P.n} child rows of {F.places} places past 2^63"
    let TU : Tab (.atom .i64) (F.app fun _ => B) :=
      ⟨P.n, P.key, ← Tab.rollF (B := B) (Lang.PF.ofV (← ValsB.gather P.n P.key.enc (Lang.PF.toV Sl))) P.val⟩
    let V ← TU.union TL
    let N ← Tab.comp V (← (h.runE { dom := some ⟨V.n, V.val⟩ }))
    W.union ⟨N.n, ← colArr .add N.n N.key.enc (← colConst N.n a.toUInt64), N.val⟩

/-- `h` on `1 + i64` rows, as a table: `null ↦ 0` and `v ↦ v, v + 1` for `v = 0, 1, 2`. -/
def natH : Rel (NatF.app fun _ => .atom .i64) (.atom .i64) := .tab (do
  let k ← Opt.concat 7 (← Opt.nuls .i64 1) (Opt.ofArr (Arr.ofFn .i64 6 fun j => j.1.toUInt64 / 2))
  pure ⟨7, ValsB.ofOpt (a := .one) (b := .atom .i64) rfl k, Arr.ofFn .i64 7 fun j => #[0, 0, 1, 1, 2, 2, 3][j.1]?.getD 0⟩)

-- `⦇[0, 𝟙 ∪ suc]⦈`-like fold on the naturals `0, 1, 2`: the images of each root are `0 … value`
#guard (do
    let L ← Tab.levels natX
    let r ← Tab.cataRounds (Tab.cataRelStep natX L natH) L.nlev emptyI
    pure (r.toList.filter (·.1 < 3) == [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]) : Except String Bool) matches .ok true
-- a 2-place `F` is refused
#guard (do
    let L ← Tab.levels binT
    Tab.cataRelStep binT L (.lazy fun _ => .tab (.error "unused")) 0 emptyI : Except String _) matches
  .error "cata: a shape row of F has 2 X places; the relation path joins one child per row (see Vals.alphaConv)"

/-- **`rootOf`**: the root value of each demanded cell. Level 0 lists the cells' roots in cell order, so cell `i`'s root
is sorted node `i`; the cells joined to `X₀` (every level's rows) give `(cell, w)`, canonical as `GenK.fold`'s output.
A cell with no row has no root: the error names the first. -/
def Tab.rootOf {F : Lang.PF Obj true} {n : USize} {B : Obj} (X : Vals (.fix F) n) (L : Levels)
    (X₀ : Tab (.atom .i64) B) : Except String (Tab (.fix F) B) :=
  do
    let ⟨_, lo, hi, _, _⟩ := X
    if n = 0 then return ← Tab.zero
    let w ← colMap .sub n hi.enc lo.enc
    let ⟨e, ps⟩ ← whereArr n (← colMap .eq n w (← colConst n 0))
    if h : 0 < e.toNat then throw s!"cata: cell {← ps.read ⟨0, h⟩} is empty"
    let (_, c0, _) ← L.bounds 0
    if c0 ≠ n then throw s!"cata: level 0 has {c0} roots for {n} cells"
    Tab.canon (← Tab.comp (⟨n, X, ← Arr.pos n⟩ : Tab (.fix F) (.atom .i64)) X₀)

-- the roots of the cells `0, 1, 2` of `natX`: their images are `{0}`, `{0, 1}`, `{0, 1, 2}`, six rows
#guard (do
    let L ← Tab.levels natX
    let r ← Tab.rootOf natX L (← Tab.cataRounds (Tab.cataRelStep natX L natH) L.nlev emptyI)
    pure (r.n == 6) : Except String Bool) matches .ok true

end Rel
