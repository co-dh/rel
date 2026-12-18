module

public import Rel.Lang.PreludeRows
public import Rel.Run.Lang.Embed
public import Rel.Run.Lang.Expand
public import Rel.Lang.GenSound
public import Rel.Lang.ConvSpec
public import Rel.Lang.RowDen
public import Rel.Lang.Laws.Power
public import Rel.Lang.Laws.Absorb
public import Rel.Lang.Den
public import Rel.Core.Allegory
public import Rel.Lang.Laws.Ecomp
public import Rel.Lang.Laws.EstMap
public import Rel.Lang.Laws.FoldUP
public import Rel.Lang.Laws.PermConv
public import Rel.Core.Fix
public import Rel.Core.Step

@[expose] public section

/-! `suffix : [α] ⟶ [α] ≜ cat° π₂` (`Programs/Prelude.lean`) means the row `suffix`'s `rowDens` term, `ys <:+ xs`
    (B10b): the definition's term is built here, `cat°` as the row `uncat` its `conv` names. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- **The row `suffix` is `<:+`**: `ys` is the second half of a split of `xs`. -/
theorem Prim.den_suffix {B : Obj} : Prim.den (rowOf "suffix") (.arr B) (.arr B) [] = splitDen false B.El :=
  Prim.den_splitRow false

theorem Prim.den_suffix_iff {B : Obj} (xs ys : Obj.El (.arr B)) :
    Prim.den (rowOf "suffix") (.arr B) (.arr B) [] xs ys ↔ (ys <:+ xs) := by
  rw [Prim.den_suffix]; exact splitDen_iff _ xs ys

end Rel.Lang
