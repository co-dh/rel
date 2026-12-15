module

public import Rel.Run.Gather

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.treeCheck`: a `fix F` column holds, besides the shape rows of its trees, the column `d` of their depths
(architecture §8.7), read in a cell relative to its root (`d - d[lo]`). `d` is determined by the rows (`F.Sh.2`), so
a table whose cells read some other depth is malformed; this is the one check of it. -/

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

/-- The first of the `fuel` preorder rows of `rs` from `j` on whose `d - base` (`ds`) is not its depth, with that
depth; `st` the children each open ancestor still owes, innermost first, so a row's depth is the count of ancestors
still owing once those owing none are closed. -/
def depthBadAt {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (base : Int) :
    (fuel j : Nat) → List Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, j, st =>
    let st := st.dropWhile (· == 0)
    if h : j < rs.size then
      if (ds[j]?.getD 0) - base == st.length then
        depthBadAt ar rs ds base fuel (j + 1) (ar rs[j] :: match st with | [] => [] | k :: r => (k - 1) :: r)
      else some (j, st.length)
    else none

/-- The first cell `P` owns in which some node's `d - d[lo]` is not its preorder depth (`depthBadAt`, read as
`ValsB.treeCheck` reads it): the depth clause of `ValsB.WFOn`, checked where a `fix F` side enters. -/
def cellDepthBad {o : Bool} {n m : USize} (F : Lang.PF Obj true) (lo hi : ColB o .i64 n) (d : Arr .i64 m)
    (f : Lang.PF.Cols false F m) (P : Fin n.toNat → Bool) : Option (Fin n.toNat) :=
  let rs := Lang.PF.rowsImpl f; let ds := (Arr.rowsImpl d).map (·.toInt)
  let los := ColB.rowsImpl lo; let his := ColB.rowsImpl hi
  firstBad (fun i => let a := (los[i.1]?.getD 0).toInt.toNat; let b := (his[i.1]?.getD 0).toInt.toNat
    !P i || (depthBadAt F.Sh.2 rs ds (ds[a]?.getD 0) (b - a) a []).isNone) 0

/-- A sum side's check from the view of its columns over the rows `P` owns: the band holds no side, a tag and two
summands check each over the rows of `P` its tag names. -/
def sumTreeOf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    (cx : va n → (Fin n.toNat → Bool) → Except String Unit) (cy : vb n → (Fin n.toNat → Bool) → Except String Unit)
    (P : Fin n.toNat → Bool) : SV va vb n bd → Except String Unit
  | .opt .. => pure ()
  | .gen _ tag x y => let ts := Arr.rowsImpl tag
    do cx x (fun i => P i && !(ts[i.1]?.getD false)); cy y (fun i => P i && (ts[i.1]?.getD false))

mutual
/-- Every `fix F` column of `x` (a payload's included), over the rows `P` owns, has each owned cell one tree of its
shape rows (`cellTreeBad`) and each node's depth in it as `d - d[lo]` (`depthBadAt`); the error names the cell or the
node (its row in the payload) and both depths. -/
def ValsB.treeCheck : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → (Fin n.toNat → Bool) → Except String Unit
  | _, .atom _, _, _, _ => pure ()
  | _, .prod _ _, _, x, P => do ValsB.treeCheck x.1 P; ValsB.treeCheck x.2 P
  | _, .arr _, _, ⟨_, _, _, f⟩, _ => ValsB.treeCheck f fun _ => true
  | _, .set _, _, ⟨_, _, _, f⟩, _ => ValsB.treeCheck f fun _ => true
  | _, .nonEmpty _, _, ⟨_, _, _, f⟩, _ | _, .vec _ _, _, ⟨_, _, _, f⟩, _ | _, .bag _, _, ⟨_, _, _, f⟩, _ => ValsB.treeCheck f fun _ => true
  | _, .sum a b, _, s, P => sumTreeOf (fun x P => ValsB.treeCheck (o := true) (A := a) x P)
      (fun y P => ValsB.treeCheck (o := true) (A := b) y P) P (ValsB.view s)
  | _, .one, _, _, _ => pure ()
  | _, .fix F, n, ⟨m, lo, hi, d, f⟩, P => do
    let los := ColB.rowsImpl lo; let his := ColB.rowsImpl hi
    if let some i := cellTreeBad F lo hi f P then
      throw s!"treeCheck: cell {i}: its rows [{los[i.1]?.getD 0}, {his[i.1]?.getD 0}) are not one tree"
    let rs := Lang.PF.rowsImpl f; let ds := (Arr.rowsImpl d).map (·.toInt)
    for h : i in [0:n.toNat] do
      if P ⟨i, h.upper⟩ then
        let a := (los[i]?.getD 0).toInt.toNat; let b := (his[i]?.getD 0).toInt.toNat
        if let some (j, e) := depthBadAt F.Sh.2 rs ds (ds[a]?.getD 0) (b - a) a [] then
          throw s!"treeCheck: node {j}: d holds depth {(ds[j]?.getD 0) - (ds[a]?.getD 0)} in cell {i}, its place has {e}"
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

/-- A table whose `fix F` cells are each one tree and whose `fix F` columns carry the depths their shape rows
give. -/
def Tab.treeCheck {k v : Obj} (R : Tab k v) : Except String Unit := do
  ValsB.treeCheck R.key (fun _ => true); ValsB.treeCheck R.val (fun _ => true)

/-- The tree `root(1, 2)` of `F3 = i64 + X × X`: three nodes in preorder, the root a product row. -/
abbrev F3 : Lang.PF Obj true := .sum (.const (.atom .i64)) (.prod (.X 0) (.X 0) rfl) rfl

/-- One cell `[0, e)` over the 3 nodes of a tree of `F3` whose depths are `d` (the root's right: `0, 1, 1`). -/
def tree3 (d : Fin (3 : USize).toNat → UInt64) (e : UInt64 := 3) (v : Fin (3 : USize).toNat → UInt64 := fun j => j.1.toUInt64) :
    Except String (Tab (.fix F3) .one) := do
  pure ⟨1, ⟨3, Arr.ofFn .i64 1 fun _ => 0, Arr.ofFn .i64 1 fun _ => e, Arr.ofFn .i64 3 d,
    Arr.bools 3 (· == 0), ← Opt.ofArr (Arr.ofFn .i64 3 v), ((), ())⟩, ()⟩

#guard (tree3 (fun j => if j.1 == 0 then 0 else 1) >>= Tab.treeCheck) matches .ok ()
-- read relative to the cell's root: the depths `5, 6, 6` of a tree built inside another
#guard (tree3 (fun j => if j.1 == 0 then 5 else 6) >>= Tab.treeCheck) matches .ok ()
#guard match tree3 (fun j => j.1.toUInt64) >>= Tab.treeCheck with
  | .error s => s == "treeCheck: node 2: d holds depth 2 in cell 0, its place has 1"
  | .ok _ => false
#guard match tree3 (fun j => if j.1 == 2 then 1 else 0) >>= Tab.treeCheck with
  | .error s => s == "treeCheck: node 1: d holds depth 0 in cell 0, its place has 1"
  | .ok _ => false
-- the cell `[0, 2)` is the root and its left leaf: one subtree still owed
#guard match tree3 (fun j => if j.1 == 0 then 0 else 1) 2 >>= Tab.treeCheck with
  | .error s => s == "treeCheck: cell 0: its rows [0, 2) are not one tree"
  | .ok _ => false

end Rel
