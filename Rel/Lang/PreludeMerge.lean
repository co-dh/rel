module

public import Rel.Lang.LoopMerge
public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeDfn
public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeLoop
public import Rel.Lang.PreludeOrd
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
public import Rel.Lang.PreludeTakeDrop

@[expose] public section

/-! `merge(Q) ≜ ⟨⟨𝟙, nil⟩, cat⟩ loop(π₁ (l …)) π₂` (`Programs/Prelude.lean`) means the row `merge`'s `rowDens` term,
    `List.merge` by `Q`'s test (B10b, architecture §4 "merge(Q)"): the state is `((xs, ys), acc)`, the clock `cat(x, y)`
    gives `|x| + |y|` rounds, each moves the head of `xs` (when `a Q b` or `ys` is empty) or of `ys` onto `acc`.
    The loop's step is `mstep`; after `t` rounds `acc ++ merge xs ys = merge x y` and `|xs| + |ys| = |x| + |y| - t`
    (`mstep_inv`), so the final state has empty lists and `acc = merge x y` (`loopDen_merge`). -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc
open Classical

/-- `at(0)` as the prelude elaborates it: `Tm.at0` with the one-row table `{(0, 0)}` of `i64` for `0`. -/
def Tm.zeroTop {A : Obj} : Tm A (.atom .i64) :=
  .top (.val (Gen.relV (.atom .i64) (.atom .i64) (USize.ofNat 1)
    (Gen.atom .i64 (USize.ofNat 1) [0]) (Gen.atom .i64 (USize.ofNat 1) [0])).1)

def Tm.headAt {B : Obj} : Tm (.arr B) B := .comp (.pair .id Tm.zeroTop) (.prim indexRow)

theorem Tm.headAt_den (ρ : Val) {B : Obj} (xs : Obj.El (.arr B)) (b : Obj.El B) :
    (Tm.headAt (B := B)).den ρ xs b ↔ ∃ h : 0 < xs.length, b = xs[0]'h := by
  rw [← Tm.at0_den ρ xs b]
  have hz := Tm.zeroLit_den ρ
  simp only [Tm.den] at hz
  simp only [Tm.headAt, Tm.zeroTop, Tm.at0, Tm.den, Gen.atom_zero, hz]

set_option hygiene false in
/-- The merge loop's state `((xs, ys), acc)`. -/
local notation "𝕊" => Obj.prod (Obj.prod (Obj.arr B) (Obj.arr B)) (Obj.arr B)

end Rel.Lang
