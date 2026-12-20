module public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Lang.Laws.NextGreater public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.Laws.NextGreater @[expose] public section

/-! # The monotone stack (next greater element)

For a simple injective `s` (a rank to an index, as `iasc` gives), each index of `s` to the index of the first later
rank whose element is above its own: LeetCode 496's next greater element, and the jumps of 975 (`OddEvenJump`). The
specification `firstAbove` is a least later rank; the program `nxt` is q's monotone stack, bound to it by `nxtSpec`. -/

rel_module

namespace Rel.Programs.MonoStack
open Rel Rel.Prog Rel.Prelude

/-- an index, a rank -/
abbrev I : Obj := Obj.long

/-- the specification: from a rank, the least later rank whose element under `s` is above its own -/
def firstAbove (s : I ⟶ I) : I ⟶ I := Λ ((· < ·) ⊓ s ≫ (· < ·) ≫ s°) ≫ est (· < ·)
/-- the monotone stack at `x`: the stack is the set of the visible indices (ascending, its least on top); pop those
    below `x`, record `x` with the least left, push `x` -/
def push : I × (I.P × (I × I).P) ⟶ I.P × (I × I).P :=
  let up : I × (I.P × (I × I).P) ⟶ I := π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ (· < ·)
  ⟨Λ (π₁ ⊔ up), Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ up ≫ est (· ≤ ·)⟩)⟩
/-- q's nxt: for each element of `s`, the first later element of `s` above it, by the stack over `s` from its end -/
def nxt (s : I ⟶ I) : I ⟶ I := ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ ⦇⟨Λ ⊥, Λ ⊥⟩, push⦈ʳ ≫ π₂ ≫ elems ≫ ∋)

/-- the stack computes the specification, carried from ranks to indices by `s` -/
theorem nxtSpec (s : I ⟶ I) (hs : s° ≫ s ≤ 𝟙) (hi : s ≫ s° ≤ 𝟙) : s° ≫ firstAbove s ≫ s = nxt s :=
  calc s° ≫ firstAbove s ≫ s = nxt s := by rel_step [firstAbove, nxt, push] (stackNext s hs hi)

/--
warning: #rel_compile: no `Rel.Programs.MonoStack.firstAbove.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.MonoStack.push.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.MonoStack.nxt.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen, Bool.false]
-/
#guard_msgs in
#rel_compile prog
