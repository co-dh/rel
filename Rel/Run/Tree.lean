module

public import Rel.Run.Core

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.treeCheck`: a `fix F` column holds, besides the shape rows of its trees, the column `d` of their child counts
(architecture §8.7). `d` is determined by the rows (`F.Sh.2`), so a table read from a file that holds some other `d`
is malformed; this is the one check of it, which a reader runs once (`Rel/Run/Table.lean`). -/

namespace Rel

/-- A sum side's check from the view of its columns: the band holds no side, a tag and two summands check both. -/
def sumTreeOf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType} (cx : va n → Except String Unit)
    (cy : vb n → Except String Unit) : SV va vb n bd → Except String Unit
  | .opt .. => pure ()
  | .gen _ _ x y => do cx x; cy y

mutual
/-- Every `fix F` column of `x` (a payload's included) has the child count `F.Sh.2` of each shape row as its `d`; the error
names the node (its row in the payload) and both counts. -/
def ValsB.treeCheck : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Except String Unit
  | _, .atom _, _, _ => pure ()
  | _, .prod _ _, _, x => do ValsB.treeCheck x.1; ValsB.treeCheck x.2
  | _, .arr _, _, ⟨_, _, _, f⟩ => ValsB.treeCheck f
  | _, .sum a b, _, s => sumTreeOf (fun x => ValsB.treeCheck (o := true) (A := a) x)
      (fun y => ValsB.treeCheck (o := true) (A := b) y) (ValsB.view s)
  | _, .one, _, _ => pure ()
  | _, .fix F, _, ⟨m, _, _, d, f⟩ => do
    for h : j in [0:m.toNat] do
      let i : Fin m.toNat := ⟨j, h.upper⟩
      let c := F.Sh.2 (Lang.PF.row f i)
      unless (d.get i).toInt = c do
        throw s!"treeCheck: node {j}: d holds {(d.get i).toInt} children, its shape row has {c}"
    Lang.PF.treeCheck f
/-- `ValsB.treeCheck` of the columns of `F`'s shape rows. -/
def Lang.PF.treeCheck : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → Except String Unit
  | _, _, .one, _, _ => pure ()
  | _, _, .const _, _, x => ValsB.treeCheck x
  | _, _, .X, _, _ => pure ()
  | _, _, .sum f g _, _, s => sumTreeOf (fun x => Lang.PF.treeCheck (o := true) (F := f) x)
      (fun y => Lang.PF.treeCheck (o := true) (F := g) y) (scView _ s)
  | _, _, .prod _ _ _, _, x => do Lang.PF.treeCheck x.1; Lang.PF.treeCheck x.2
end

/-- A table whose `fix F` columns carry the child counts their shape rows give. -/
def Tab.treeCheck {k v : Obj} (R : Tab k v) : Except String Unit := do
  ValsB.treeCheck R.key; ValsB.treeCheck R.val

/-- The tree `root(1, 2)` of `F3 = i64 + X × X`: three nodes in preorder, the root a product row. -/
abbrev F3 : Lang.PF Obj true := .sum (.const (.atom .i64)) (.prod .X .X rfl) rfl

/-- One cell holding the 3-node tree of `F3` whose child counts are `d` (the root's right: `2, 0, 0`). -/
def tree3 (d : Fin (3 : USize).toNat → UInt64) : Tab (.fix F3) .one :=
  ⟨1, ⟨3, Arr.ofFn .i64 1 fun _ => 0, Arr.ofFn .i64 1 fun _ => 3, Arr.ofFn .i64 3 d,
    Arr.bools 3 (· == 0), Opt.ofArr (Arr.ofFn .i64 3 fun j => j.1.toUInt64), ((), ())⟩, ()⟩

#guard (tree3 fun j => if j.1 == 0 then 2 else 0).treeCheck matches .ok ()
#guard match (tree3 fun j => if j.1 == 0 then 1 else 0).treeCheck with
  | .error s => s == "treeCheck: node 0: d holds 1 children, its shape row has 2"
  | .ok _ => false
#guard match (tree3 fun j => if j.1 == 2 then 1 else if j.1 == 0 then 2 else 0).treeCheck with
  | .error s => s == "treeCheck: node 2: d holds 1 children, its shape row has 0"
  | .ok _ => false

end Rel
