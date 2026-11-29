module

public import Rel.Run.List

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `α : F(fix F) ⟶ fix F` on columns (architecture §8.4 step 6, §8.7; `Lang.PF.alpha` its specification): each row of
`F(fix F)` becomes one tree, its root shape row followed by the rows of its subtrees in preorder. The trees are built
as `cons` builds a list: the root rows `τ`'d into one-element cells (`Vals.tau`), then each `X` place's cells joined
on (`Vals.cat`), the payload `arr (long × F(1))` — the `d` column and the shape columns — read back as a `fix F`
payload (`Lang.PF.ofV`). No kernel of its own: a `fix F` payload is an `arr` payload of `long × F(1)`. -/

namespace Rel
open Rel.Kernel Rel.Verify

/-- `F`'s shape columns as the side `F(1)` they store: the same columns, the sum's band being `F(1)`'s by definition
(`Lang.PF.Cols`). -/
def Lang.PF.toV : {o b : Bool} → {G : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o G n →
    ValsB o (G.app fun _ => .one) n
  | _, _, .one, _, _ => ()
  | _, _, .const _, _, x => x
  | _, _, .X _, _, _ => ()
  | _, _, .sum f g _, _, s => match scView _ s with
    | .opt h x => ValsB.ofOpt h x
    | .gen h tag x y => ValsB.ofGen h tag (Lang.PF.toV (G := f) x) (Lang.PF.toV (G := g) y)
  | _, _, .prod _ _ _, _, x => (Lang.PF.toV x.1, Lang.PF.toV x.2)

/-- `Lang.PF.toV`'s inverse: a side of `F(1)` as `F`'s shape columns. -/
def Lang.PF.ofV : {o b : Bool} → {G : Lang.PF Obj b} → {n : USize} → ValsB o (G.app fun _ => .one) n →
    Lang.PF.Cols o G n
  | _, _, .one, _, _ => ()
  | _, _, .const _, _, x => x
  | _, _, .X _, _, _ => ()
  | _, _, .sum f g _, n, s => match ValsB.view s with
    | .opt h x => (SV.opt (va := fun l => Lang.PF.Cols true f l) (vb := fun r => Lang.PF.Cols true g r) (n := n) h x).cols
    | .gen h tag x y => (SV.gen (va := fun l => Lang.PF.Cols true f l) (vb := fun r => Lang.PF.Cols true g r)
        h tag (Lang.PF.ofV (G := f) x) (Lang.PF.ofV (G := g) y)).cols
  | _, _, .prod _ _ _, _, x => (Lang.PF.ofV x.1, Lang.PF.ofV x.2)

/-- A bound column with every row a value: itself where no row is null (`o = false`), else `max` with `0`, which reads
a null as `0` (null orders below every value, `Op.nulFold`), so a row the column does not own is the empty cell `[0, 0)`. -/
def ColB.bound : {o : Bool} → {n : USize} → ColB o .i64 n → Except String (Arr .i64 n)
  | false, _, x => pure x
  | true, n, x => do Arr.of .i64 n (← colMap .max n (Opt.enc x) (← colConst n 0)) "alpha: a subtree's bound"

/-- The cells of the subtrees `x` holds as cells of `arr (long × F(1))`: the bounds as they are (`ColB.bound`), the
payload the `d` column and the shape columns (`Lang.PF.toV`). -/
def Vals.child {F : Lang.PF Obj true} {o : Bool} {n : USize} (x : ValsB o (.fix F) n) :
    Except String (Vals (.arr (.prod .long (F.app fun _ => .one))) n) :=
  match x with
  | ⟨m, lo, hi, d, f⟩ => do pure ⟨m, ← ColB.bound lo, ← ColB.bound hi, (d, Lang.PF.toV f)⟩

/-- A side of `t` read as the band column `Opt t'`, where it is one (`t = t'`). -/
def ValsB.asOpt {n : USize} (t' : QAtomicType) : {A : Obj} → ValsB true A n → Option (Opt t' n)
  | .atom t, x => if h : t = t' then some (h ▸ x) else none
  | _, _ => none

/-- A side `x` of `G(fix F)` taken apart: the root shape rows, a side of `G(1)`, and one cell column per `X` place of
`G`, in preorder, each row the subtree at that place, `[]` where the row's summand has no such place. A sum whose
summands `X` and an atom `t` with blocks has a tag at `G(fix F)` and the band `Opt t` at `G(1)` (`Obj.band`): the
atom's own column is that band, its rows of the `X` summand being null (`ValsB.WFOn`). -/
def Lang.PF.unroll (F : Lang.PF Obj true) : {o b : Bool} → (G : Lang.PF Obj b) → {n : USize} →
    ValsB o (G.app fun _ => .fix F) n →
    Except String (ValsB o (G.app fun _ => .one) n × List (Vals (.arr (.prod .long (F.app fun _ => .one))) n))
  | _, _, .one, _, _ => pure ((), [])
  | _, _, .const _, _, x => pure (x, [])
  | _, _, .X _, _, x => do pure ((), [← Vals.child x])
  | _, _, .prod f g _, _, x => do
    let (r₁, c₁) ← Lang.PF.unroll F f x.1
    let (r₂, c₂) ← Lang.PF.unroll F g x.2
    pure ((r₁, r₂), c₁ ++ c₂)
  | _, _, .sum f g _, _, s => match ValsB.view s with
    | .opt (t := t) _ x => match h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) with
      | .some t' => if ht : t = t' then pure (ValsB.ofOpt h (ht ▸ x), []) else throw "alpha: the band atoms differ"
      | .none => throw "alpha: a band at F(fix F) and none at F(1)"
    | .gen _ tag x y => do
      let (r₁, c₁) ← Lang.PF.unroll F f x
      let (r₂, c₂) ← Lang.PF.unroll F g y
      match h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) with
      | .none => pure (ValsB.ofGen h tag r₁ r₂, c₁ ++ c₂)
      | .some t => match ValsB.asOpt t y with
        | .some b => pure (ValsB.ofOpt h b, c₁ ++ c₂)
        | .none => throw "alpha: a band at F(1) whose right summand is no atom column"

/-- The `d` column of the trees `α` builds from the root depths `z` (`0`) and the subtree cells `cs` (architecture
§8.7): each row of a subtree `d - d[lo] + 1`, its depth relative to the subtree's root plus the step from the new root.
Per cell, not per payload row: cells share payload rows at different `d[lo]`, so each cell's rows are EXPANDed, their
shifted `d` laid out by `Vals.cells` and joined by `Vals.cat`, whose layout reads only the widths, as the shapes are. -/
def alphaDepth {B : Obj} {n : USize} (z : Arr .i64 n) (cs : List (Vals (.arr (.prod .long B)) n)) :
    Except String (Vals (.arr .long) n) := do
  cs.foldlM (fun Z c => match c with
    | ⟨m, lo, hi, (d, _)⟩ => do
      let w ← colMap .sub n hi.enc lo.enc
      let (T, G, u) ← expand n w
      let s ← kgather T G n lo.enc
      let e ← colMap .sub T (← kgather T (← colMap .add T s u) m d.enc) (← kgather T s m d.enc) .i64 .i64 []
        [(.add, 1)]
      Vals.cat Z (← Vals.cells n w (← Arr.of .i64 T e "alpha: a subtree's depths"))) (← Vals.tau z)

/-- **`α` on the rows of `X`**: row `i` the tree whose root is the shape row of `X[i]` and whose subtrees are those at
its `X` places, `[root] ++ t₁ ++ … ++ tₖ` built as `cons` builds a list (`Vals.tau`, `Vals.cat`), its `d` column the
depths, the root's `0` (`alphaDepth`). -/
def Vals.alpha {F : Lang.PF Obj true} {n : USize} (X : Vals (F.app fun _ => .fix F) n) :
    Except String (Vals (.fix F) n) := do
  if 2 ^ 63 ≤ n.toNat then throw s!"alpha: {n} rows past 2^63"
  let (r, cs) ← Lang.PF.unroll F F X
  let z ← Arr.of .i64 n (← colConst n 0) "alpha: the root depths"
  let Z₀ ← Vals.tau ((z, r) : Vals (.prod .long (F.app fun _ => .one)) n)
  match ← cs.foldlM Vals.cat Z₀, ← alphaDepth z cs with
  | ⟨m, lo, hi, (_, g)⟩, ⟨m', _, _, d⟩ =>
    if h : m' = m then pure ⟨m, lo, hi, h ▸ d, Lang.PF.ofV g⟩
    else throw s!"alpha: {m'} depths for {m} shape rows"

/-- **`X ≫ α`** as a table: the graph of `α` on the rows of `X`, then `canon`. -/
def Tab.alpha {F : Lang.PF Obj true} {n : USize} (X : Vals (F.app fun _ => .fix F) n) :
    Except String (Tab (F.app fun _ => .fix F) (.fix F)) := do
  Tab.canon ⟨n, X, ← Vals.alpha X⟩

/-- `fix(1 + X × X)`, the binary trees. -/
abbrev Bin : Lang.PF Obj true := .sum .one (.prod (.X 0) (.X 0) rfl) rfl

/-- The leaf `inl ()` of `Bin` as the subtree of row 1 of two rows (row 0 none): one node, stored at depth `d₀` (a
leaf of a tree built before, read relative to itself). -/
def binLeaf (d₀ : UInt64) : ValsB true (.fix Bin) 2 :=
  ⟨1, Opt.ofArr (Arr.ofFn .i64 2 fun _ => 0), Opt.ofArr (Arr.ofFn .i64 2 fun j => j.1.toUInt64),
    Arr.ofFn .i64 1 fun _ => d₀, (Arr.bools 1 fun _ => false, (), ((), ()))⟩

/-- Two rows of `Bin(fix Bin)`: `inl ()` and `inr (leaf, leaf)`, the leaves stored at depths `d₁`, `d₂`. -/
def binX (d₁ d₂ : UInt64) : Vals (Bin.app fun _ => .fix Bin) 2 :=
  ValsB.ofGen (a := .one) (b := .prod (.fix Bin) (.fix Bin)) rfl (Arr.bools 2 (· == 1)) () (binLeaf d₁, binLeaf d₂)

-- the leaves' stored depths `7` and `3` become `1` under the new root (`alphaDepth`), as `treeCheck` reads them
#guard [(0, 0), (7, 3)].all fun (d₁, d₂) => match Tab.alpha (binX d₁ d₂) with
  | .ok T => T.treeCheck matches .ok () && T.n == 2 &&
      (T.toList.map (·.2.1)) == [[.inl ()], [.inr ((), ()), .inl (), .inl ()]]
  | .error _ => false

/-! `α° : fix F ⟶ F(fix F)` on columns: the root shape rows gathered at `lo`, the one subtree of a tree the rest of its
rows `[lo + 1, hi)` over the same payload. Only `F` with at most one `X` place per shape row (`Lang.PF.places`): with
two, where the first subtree ends needs a walk over the preorder rows (`treeNeed`), not built here. -/

/-- The most `X` places a shape row of `G` has. -/
def Lang.PF.places : {b : Bool} → Lang.PF Obj b → Nat
  | _, .one => 0
  | _, .const _ => 0
  | _, .X _ => 1
  | _, .sum f g _ => max f.places g.places
  | _, .prod f g _ => f.places + g.places

/-- The positions `ix` that the summand `s` of the tags `tag` owns: `ix` where the tag is `s`, else `n` (`max` with
`n` times the other tag), the row past the `n` rows that `Opt.nulRow` makes null. -/
def Arr.ownIx {n : USize} (s : Bool) (tag : Arr .u1 n) (ix : Arr .i64 n) : Except String (Arr .i64 n) := do
  let k ← colArr .first n tag.enc tag.enc .i64 .i64 [] ((if s then [(.not, 0)] else []) ++ [(.mul, n.toUInt64)])
  colArr .max n ix.enc k.enc .i64 .i64 [] [] (by lockstep) (.inr (nulFree₂ ix.plain k.plain))

/-- The bound column `x` with one null row after its `n` rows, where a gather at `n` reads a null. -/
def Opt.nulRow {n : USize} (x : Arr .i64 n) : Except String (Opt .i64 (n + 1)) := do
  Opt.concat (n + 1) (Opt.ofArr x) (← Opt.nuls .i64 1)

/-- The unit side, where `A` is `1`. -/
def ValsB.unitOf {o : Bool} {n : USize} : (A : Obj) → Option (ValsB o A n)
  | .one => some ()
  | _ => none

/-- The band column `x` as the summand side `A`, where `A` is its atom (`ValsB.asOpt`'s inverse). -/
def ValsB.ofOptAt {n : USize} {t : QAtomicType} : (A : Obj) → Opt t n → Option (ValsB true A n)
  | .atom t', x => if h : t = t' then some (h ▸ x) else none
  | _, _ => none

/-- `Lang.PF.unroll`'s inverse: the root shape rows `r` of `G(1)` and the one subtree cell `c` as a side of `G(fix F)`.
An `X` place of a summand (`o = true`) reads `c`'s bounds gathered at the owned positions `ix` from `cl`, `ch` (the
bounds of `c` with a null row `n`), so the rows the summand does not own are null. A sum whose summands are `X` and an
atom `t` is the band `Opt t` at `G(1)` and a tag at `G(fix F)`: the tag is where the band holds a value (`kscan .null`,
`not`), the atom's column the band itself. -/
def Lang.PF.roll (F : Lang.PF Obj true) {n : USize} (c : Vals (.fix F) n) (cl ch : Opt .i64 (n + 1)) :
    {o b : Bool} → (G : Lang.PF Obj b) → Arr .i64 n → ValsB o (G.app fun _ => .one) n →
    Except String (ValsB o (G.app fun _ => .fix F) n)
  | _, _, .one, _, _ => pure ()
  | _, _, .const _, _, x => pure x
  | false, _, .X _, _, _ => pure c
  | true, _, .X _, ix, _ => match c with
    | ⟨m, _, _, d, f⟩ => do pure ⟨m, ← Opt.gather n ix.enc cl, ← Opt.gather n ix.enc ch, d, f⟩
  | _, _, .prod f g _, ix, x => do pure (← Lang.PF.roll F c cl ch f ix x.1, ← Lang.PF.roll F c cl ch g ix x.2)
  | _, _, .sum f g _, ix, s => match ValsB.view s with
    | .gen _ tag x y => match h : Obj.band (f.app fun _ => .fix F) (g.app fun _ => .fix F) with
      | .none => do
        pure (ValsB.ofGen h tag (← Lang.PF.roll F c cl ch f (← Arr.ownIx false tag ix) x)
          (← Lang.PF.roll F c cl ch g (← Arr.ownIx true tag ix) y))
      | .some _ => throw "α°: a band at F(fix F) and none at F(1)"
    | .opt (t := t) _ x => match h : Obj.band (f.app fun _ => .fix F) (g.app fun _ => .fix F) with
      | .some t' => if ht : t = t' then pure (ValsB.ofOpt h (ht ▸ x)) else throw "α°: the band atoms differ"
      | .none => do
        let tag ← scanArr .null false t .u1 n Option.none [(n, x.enc)] [] [(.not, 0)]
        match ValsB.unitOf (o := true) (n := n) (f.app fun _ => .one), ValsB.ofOptAt (g.app fun _ => .fix F) x with
        | some u, some y => pure (ValsB.ofGen h tag (← Lang.PF.roll F c cl ch f (← Arr.ownIx false tag ix) u) y)
        | _, _ => throw "α°: a band at F(1) whose summands are no `X` and atom"

/-- **`α°` on the trees `X`**: row `i` the root shape row of `X[i]` (gathered at `lo`) with its subtree, the rows
`[lo + 1, hi)`, at its `X` place. -/
def Vals.alphaConv {F : Lang.PF Obj true} {n : USize} (X : Vals (.fix F) n) :
    Except String (Vals (F.app fun _ => .fix F) n) := do
  if 1 < F.places then
    throw s!"α°: a shape row of F has {F.places} X places; where its first subtree ends needs a walk over the \
      preorder rows (`treeNeed`), which needs the owner's approval: only F with at most one X place per row is built"
  match X with
  | ⟨m, lo, hi, d, f⟩ =>
    if 2 ^ 63 ≤ n.toNat + m.toNat + 1 ∨ USize.size ≤ n.toNat + 1 then throw s!"α°: {n} trees over {m} rows past 2^63"
    let r ← ValsB.gather n lo.enc (Lang.PF.toV f)
    let lo1 ← colArr .first n lo.enc lo.enc .i64 .i64 [] [(.add, 1)]
    -- `d` unchanged: the subtree cell `[lo + 1, hi)` reads its depths as `d - d[lo + 1]` (§8.7), its root's `0`
    Lang.PF.roll F ⟨m, lo1, hi, d, f⟩ (← Opt.nulRow lo1) (← Opt.nulRow hi) F (← Arr.pos n) r

/-- **`X ≫ α°`** as a table: the graph of `α°` on the trees `X`, then `canon`. -/
def Tab.alphaConv {F : Lang.PF Obj true} {n : USize} (X : Vals (.fix F) n) :
    Except String (Tab (.fix F) (F.app fun _ => .fix F)) := do
  Tab.canon ⟨n, X, ← Vals.alphaConv X⟩

/-- `fix(1 + X)`, the naturals. -/
abbrev NatF : Lang.PF Obj true := .sum .one (.X 0) rfl

/-- The naturals `0`, `1`, `2` as trees: six preorder rows `[0 | 1 0 | 2 1 0]` (`inl ()` is zero), `d` their depths
`[0 | 0 1 | 0 1 2]`. -/
def natX : Vals (.fix NatF) 3 :=
  ⟨6, Arr.ofFn .i64 3 (fun j => (j.1 * (j.1 + 1) / 2).toUInt64),
    Arr.ofFn .i64 3 (fun j => ((j.1 + 1) * (j.1 + 2) / 2).toUInt64),
    Arr.ofFn .i64 6 (fun j => if j.1 == 5 then 2 else if j.1 == 2 || j.1 == 4 then 1 else 0),
    (Arr.bools 6 fun j => j == 1 || j == 3 || j == 4, (), ())⟩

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

end Rel
