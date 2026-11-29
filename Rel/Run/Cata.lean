module

public import Rel.Run.Fix
public import Rel.Run.Alpha
public import Rel.Run.Struct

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

/-- **The child counts of a `fix F` payload**: row `i` the number of `X` places of shape row `i` (`Lang.PF.nX`), the
number of subtrees the shape row has in the preorder layout. -/
def Lang.PF.childCount {F : Lang.PF Obj true} {m : USize} (c : Lang.PF.Cols false F m) : Except String (Arr .i64 m) := do
  Arr.of .i64 m (← Lang.PF.nX c) "childCount"

/-- `fix(1 + X)`, the naturals. -/
abbrev NatF : Lang.PF Obj true := .sum .one (.X 0) rfl

-- `Bin`'s shape rows leaf, node, leaf, node: `0, 2, 0, 2`; `NatF`'s zero, succ, succ: `0, 1, 1`
#guard match Lang.PF.childCount (F := Bin) (m := 4) (Arr.bools 4 (· % 2 == 1), (), ((), ())) with
  | .ok c => (List.finRange (4 : USize).toNat).map (fun i => (c.get i).toInt) == [0, 2, 0, 2]
  | .error _ => false
#guard match Lang.PF.childCount (F := NatF) (m := 3) (Arr.bools 3 (· ≥ 1), (), ()) with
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

end Rel
