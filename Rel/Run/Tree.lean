module

public import Rel.Run.Core

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.treeCheck`: a `fix F` column holds, besides the shape rows of its trees, the column `d` of their child counts
(architecture §8.7). `d` is determined by the rows (`F.Sh.2`), so a table read from a file that holds some other `d`
is malformed; this is the one check of it, which a reader runs once (`Rel/Run/Table.lean`). -/

namespace Rel

/-- The first `i ≥ j` that fails `p`: one tail-recursive pass, no list (`firstBad_none`). -/
def firstBad {n : Nat} (p : Fin n → Bool) (j : Nat) : Option (Fin n) :=
  if h : j < n then if p ⟨j, h⟩ then firstBad p (j + 1) else some ⟨j, h⟩ else none
termination_by n - j

/-- `treeNeed ar k` of the `fuel` rows of `rs` from `j` on (`treeNeedAt_eq`): one tail-recursive walk of the payload
array, the subtrees still owed at the end, `none` where a row comes with none owed. -/
def treeNeedAt {α : Type} (ar : α → Nat) (rs : Array α) : (fuel j k : Nat) → Option Nat
  | 0, _, k => some k
  | _ + 1, j, 0 => if j < rs.size then none else some 0
  | fuel + 1, j, k + 1 => if h : j < rs.size then treeNeedAt ar rs fuel (j + 1) (k + ar rs[j]) else some (k + 1)

/-- The first cell `P` owns whose slice `[lo, hi)` of the payload rows `rs` (bounds read and clamped as
`sliceRowsImpl` reads them) is not exactly one preorder tree, `ar` a row's number of children: the node check of a
`fix F` side (`treeBad_none`, `ValsB.WFOn`'s `TreeOK` clause). -/
def treeBad {α : Type} {o : Bool} {n : USize} (ar : α → Nat) (rs : Array α) (lo hi : ColB o .i64 n)
    (P : Fin n.toNat → Bool) : Option (Fin n.toNat) :=
  let los := ColB.rowsImpl lo; let his := ColB.rowsImpl hi
  firstBad (fun i => let a := (los[i.1]?.getD 0).toInt.toNat; let b := (his[i.1]?.getD 0).toInt.toNat
    !P i || treeNeedAt ar rs (b - a) a 1 == some 0) 0

/-- `treeBad` of a `fix F` side's cells over its shape rows `f`, read once (`Lang.PF.rowsImpl`). -/
def cellTreeBad {o : Bool} {n m : USize} (F : Lang.PF Obj true) (lo hi : ColB o .i64 n) (f : Lang.PF.Cols false F m)
    (P : Fin n.toNat → Bool) : Option (Fin n.toNat) :=
  treeBad F.Sh.2 (Lang.PF.rowsImpl f) lo hi P

/-- A sum side's check from the view of its columns over the rows `P` owns: the band holds no side, a tag and two
summands check each over the rows of `P` its tag names. -/
def sumTreeOf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    (cx : va n → (Fin n.toNat → Bool) → Except String Unit) (cy : vb n → (Fin n.toNat → Bool) → Except String Unit)
    (P : Fin n.toNat → Bool) : SV va vb n bd → Except String Unit
  | .opt .. => pure ()
  | .gen _ tag x y => do cx x (fun i => P i && !tag.get i); cy y (fun i => P i && tag.get i)

mutual
/-- Every `fix F` column of `x` (a payload's included), over the rows `P` owns, has each owned cell one tree of its
shape rows (`cellTreeBad`) and the child count `F.Sh.2` of each shape row as its `d`; the error names the cell or the
node (its row in the payload) and both counts. -/
def ValsB.treeCheck : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → (Fin n.toNat → Bool) → Except String Unit
  | _, .atom _, _, _, _ => pure ()
  | _, .prod _ _, _, x, P => do ValsB.treeCheck x.1 P; ValsB.treeCheck x.2 P
  | _, .arr _, _, ⟨_, _, _, f⟩, _ => ValsB.treeCheck f fun _ => true
  | _, .sum a b, _, s, P => sumTreeOf (fun x P => ValsB.treeCheck (o := true) (A := a) x P)
      (fun y P => ValsB.treeCheck (o := true) (A := b) y P) P (ValsB.view s)
  | _, .one, _, _, _ => pure ()
  | _, .fix F, _, ⟨m, lo, hi, d, f⟩, P => do
    if let some i := cellTreeBad F lo hi f P then
      throw s!"treeCheck: cell {i}: its rows [{ColB.get lo i}, {ColB.get hi i}) are not one tree"
    for h : j in [0:m.toNat] do
      let i : Fin m.toNat := ⟨j, h.upper⟩
      let c := F.Sh.2 (Lang.PF.row f i)
      unless (d.get i).toInt = c do
        throw s!"treeCheck: node {j}: d holds {(d.get i).toInt} children, its shape row has {c}"
    Lang.PF.treeCheck f fun _ => true
/-- `ValsB.treeCheck` of the columns of `F`'s shape rows. -/
def Lang.PF.treeCheck : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n →
    (Fin n.toNat → Bool) → Except String Unit
  | _, _, .one, _, _, _ => pure ()
  | _, _, .const _, _, x, P => ValsB.treeCheck x P
  | _, _, .X _, _, _, _ => pure ()
  | _, _, .sum f g _, _, s, P => sumTreeOf (fun x P => Lang.PF.treeCheck (o := true) (F := f) x P)
      (fun y P => Lang.PF.treeCheck (o := true) (F := g) y P) P (scView _ s)
  | _, _, .prod _ _ _, _, x, P => do Lang.PF.treeCheck x.1 P; Lang.PF.treeCheck x.2 P
end

/-- A table whose `fix F` cells are each one tree and whose `fix F` columns carry the child counts their shape rows
give. -/
def Tab.treeCheck {k v : Obj} (R : Tab k v) : Except String Unit := do
  ValsB.treeCheck R.key (fun _ => true); ValsB.treeCheck R.val (fun _ => true)

/-- The tree `root(1, 2)` of `F3 = i64 + X × X`: three nodes in preorder, the root a product row. -/
abbrev F3 : Lang.PF Obj true := .sum (.const (.atom .i64)) (.prod (.X 0) (.X 0) rfl) rfl

/-- One cell `[0, e)` over the 3 nodes of a tree of `F3` whose child counts are `d` (the root's right: `2, 0, 0`). -/
def tree3 (d : Fin (3 : USize).toNat → UInt64) (e : UInt64 := 3) : Tab (.fix F3) .one :=
  ⟨1, ⟨3, Arr.ofFn .i64 1 fun _ => 0, Arr.ofFn .i64 1 fun _ => e, Arr.ofFn .i64 3 d,
    Arr.bools 3 (· == 0), Opt.ofArr (Arr.ofFn .i64 3 fun j => j.1.toUInt64), ((), ())⟩, ()⟩

#guard (tree3 fun j => if j.1 == 0 then 2 else 0).treeCheck matches .ok ()
#guard match (tree3 fun j => if j.1 == 0 then 1 else 0).treeCheck with
  | .error s => s == "treeCheck: node 0: d holds 1 children, its shape row has 2"
  | .ok _ => false
#guard match (tree3 fun j => if j.1 == 2 then 1 else if j.1 == 0 then 2 else 0).treeCheck with
  | .error s => s == "treeCheck: node 2: d holds 1 children, its shape row has 0"
  | .ok _ => false
-- the cell `[0, 2)` is the root and its left leaf: one subtree still owed
#guard match (tree3 (fun j => if j.1 == 0 then 2 else 0) 2).treeCheck with
  | .error s => s == "treeCheck: cell 0: its rows [0, 2) are not one tree"
  | .ok _ => false

end Rel
