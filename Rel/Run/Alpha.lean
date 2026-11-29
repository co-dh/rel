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

/-- The `d` of each root row: its number of subtrees, `Σ min(w, 1)` over the cell widths `w` of `cs` (a subtree is never
empty). Architecture §8.7 calls `d` the depth; `Tab.treeCheck` and this read the child count (owner question open). -/
def alphaD {B : Obj} {n : USize} (cs : List (Vals (.arr B) n)) : Except String (Arr .i64 n) := do
  let one ← colConst n 1
  let e ← cs.foldlM (fun a (c : Vals (.arr B) n) => do
    colMap .add n a (← colMap .min n (← colMap .sub n c.2.2.1.enc c.2.1.enc) one)) (← colConst n 0)
  Arr.of .i64 n e "alpha: the child counts"

/-- **`α` on the rows of `X`**: row `i` the tree whose root is the shape row of `X[i]` and whose subtrees are those at
its `X` places, `[root] ++ t₁ ++ … ++ tₖ` built as `cons` builds a list (`Vals.tau`, `Vals.cat`). -/
def Vals.alpha {F : Lang.PF Obj true} {n : USize} (X : Vals (F.app fun _ => .fix F) n) :
    Except String (Vals (.fix F) n) := do
  if 2 ^ 63 ≤ n.toNat then throw s!"alpha: {n} rows past 2^63"
  let (r, cs) ← Lang.PF.unroll F F X
  let Z₀ ← Vals.tau ((← alphaD cs, r) : Vals (.prod .long (F.app fun _ => .one)) n)
  match ← cs.foldlM Vals.cat Z₀ with
  | ⟨m, lo, hi, (d, g)⟩ => pure ⟨m, lo, hi, d, Lang.PF.ofV g⟩

/-- **`X ≫ α`** as a table: the graph of `α` on the rows of `X`, then `canon`. -/
def Tab.alpha {F : Lang.PF Obj true} {n : USize} (X : Vals (F.app fun _ => .fix F) n) :
    Except String (Tab (F.app fun _ => .fix F) (.fix F)) := do
  Tab.canon ⟨n, X, ← Vals.alpha X⟩

/-- `fix(1 + X × X)`, the binary trees. -/
abbrev Bin : Lang.PF Obj true := .sum .one (.prod (.X 0) (.X 0) rfl) rfl

/-- The leaf `inl ()` of `Bin` as the subtree of row 1 of two rows (row 0 none): one node, `d = 0`. -/
def binLeaf : ValsB true (.fix Bin) 2 :=
  ⟨1, Opt.ofArr (Arr.ofFn .i64 2 fun _ => 0), Opt.ofArr (Arr.ofFn .i64 2 fun j => j.1.toUInt64),
    Arr.ofFn .i64 1 fun _ => 0, (Arr.bools 1 fun _ => false, (), ((), ()))⟩

/-- Two rows of `Bin(fix Bin)`: `inl ()` and `inr (leaf, leaf)`. -/
def binX : Vals (Bin.app fun _ => .fix Bin) 2 :=
  ValsB.ofGen (a := .one) (b := .prod (.fix Bin) (.fix Bin)) rfl (Arr.bools 2 (· == 1)) () (binLeaf, binLeaf)

#guard match Tab.alpha binX with
  | .ok T => T.treeCheck matches .ok () && T.n == 2 &&
      (T.toList.map (·.2.1)) == [[.inl ()], [.inr ((), ()), .inl (), .inl ()]]
  | .error _ => false

end Rel
