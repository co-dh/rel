module

public import Rel.Run.Alpha

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.treeMap`: `T(f)` on a `fix F` column (architecture §8.7 "`T(f)` 与 `F(R)`", work-table step 12) where the
shape-row relation `R : F(1) ⟶ F'(1)` (`F(f, 𝟙)` at the shape rows, the payload `f` on the constants) is a function on
the rows present. One pass over the payload column, no decoding: `⟨pos, v⟩ ≫ R` with `v` the shape rows (`PF.toV`), the
images in position order the new shape columns (`PF.ofV`); `lo`, `hi`, `d` are not touched. Not in `Tree.lean`, which
`Rel.Run.Cols` imports, before `Tab.comp`. -/

namespace Rel
open Rel.Kernel

/-- **`T(R)` on the trees `X`** where `R` is a function on the shape rows `X` holds: `none` where some row has no image
or two (the caller runs the definition `⦇F(R, 𝟙) α⦈`, as `Tab.map` runs its fold). The check "each of the `m` positions
has exactly one image" is `Tab.map`'s: `C.n = m` and `C.dom.n = m`. The result must again be trees: `R` keeps each
row's number of children (`Tab.treeCheck`), else an error names the cell or node. -/
def Tab.treeMap {F F' : Lang.PF Obj true} {n : USize} (R : Tab (F.app fun _ => .one) (F'.app fun _ => .one))
    (X : Vals (.fix F) n) : Except String (Option (Tab (.fix F) (.fix F'))) :=
  match X with
  | ⟨m, lo, hi, d, f⟩ => do
    let C ← (⟨m, ← Arr.pos m, Lang.PF.toV f⟩ : Tab .long (F.app fun _ => .one)).comp R
    if h : C.n = m then
      if (← C.dom).n == m then
        let T : Tab (.fix F) (.fix F') := ⟨n, ⟨m, lo, hi, d, f⟩, ⟨m, lo, hi, d, Lang.PF.ofV (h ▸ C.val)⟩⟩
        T.treeCheck; pure (some T)
      else pure none
    else pure none

/-- The shape columns of `F3`'s three nodes `inr, inl v₁, inl v₂` (`tree3`), the leaves holding `v`. -/
def nodes3 (v : Fin (3 : USize).toNat → UInt64) : Except String (Lang.PF.Cols false F3 3) := do
  pure (Arr.bools 3 (· == 0), ← Opt.ofArr (Arr.ofFn .i64 3 v), ((), ()))

/-- The function `inl x ↦ inl (x + 10)`, `inr ↦ inr`, given on the three rows `tree3` holds (as a table, `T(f)`'s
`F(f, 𝟙)` at the node rows). -/
def add10 : Except String (Tab (F3.app fun _ => .one) (F3.app fun _ => .one)) := do
  pure ⟨3, Lang.PF.toV (← nodes3 fun j => j.1.toUInt64), Lang.PF.toV (← nodes3 fun j => j.1.toUInt64 + 10)⟩

-- the payloads `0, 1, 2` become `10, 11, 12`, the tags, `d`, `lo`, `hi` stay
#guard match (do
    let d : Fin (3 : USize).toNat → UInt64 := fun j => if j.1 == 0 then 0 else 1
    let some T ← Tab.treeMap (← add10) (← tree3 d).key | pure false
    let U ← tree3 d 3 (fun j => j.1.toUInt64 + 10)
    pure (T.treeCheck matches .ok () && T.n == 1 && (T.toList.map (·.2.1)) == (U.toList.map (·.1.1)))
      : Except String Bool) with
  | .ok b => b
  | .error _ => false
-- a row with no image (a leaf `3` outside `add10`'s three rows): not a function, the fallback signal
#guard match (do
    Tab.treeMap (← add10) (← tree3 (fun j => if j.1 == 0 then 0 else 1) 3 (fun j => j.1.toUInt64 + 3)).key
      : Except String _) with
  | .ok none => true
  | _ => false

end Rel
