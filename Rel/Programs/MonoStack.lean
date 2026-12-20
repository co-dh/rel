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

/-- the specification: from a rank, the least later rank whose element under `s` is in `R` from its own -/
def firstAbove (R s : I ⟶ I) : I ⟶ I := Λ ((· < ·) ⊓ s ≫ R ≫ s°) ≫ est (· < ·)
/-- the monotone stack at `x`: the stack is the set of the visible elements, each in `R` from those nearer; pop the
    tops `t` not in `R` from `x`, record `x` with the `R`-least kept (the top), push `x` -/
def push (R : I ⟶ I) : I × (I.P × (I × I).P) ⟶ I.P × (I × I).P :=
  let up : I × (I.P × (I × I).P) ⟶ I := π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ R
  ⟨Λ (π₁ ⊔ up), Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ up ≫ est R⟩)⟩
/-- q's `nextBy[r]`: for each element of `s`, the first later element of `s` in `R` from it, by the stack over `s`
    from its end -/
def nxt (R s : I ⟶ I) : I ⟶ I :=
  ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ ⦇⟨Λ ⊥, Λ ⊥⟩, push R⦈ʳ ≫ π₂ ≫ elems ≫ ∋)

/-- the stack computes the specification, carried from ranks to elements by a simple `s`, for an antisymmetric `R`
    where a popped top answers nobody to its left: `R(z,t)` gives `R(z,y)` or `R(y,t)` (`<`, `≤`, `>`, `≥`) -/
theorem nxtSpec (R s : I ⟶ I) (hs : s° ≫ s ≤ 𝟙) (hA : R ⊓ R° ≤ 𝟙) (hH : ⟨R, ⊤⟩ ≤ ⟨⊤, R⟩ ⊔ ⊤ ≫ ⟨𝟙, R°⟩) :
    s° ≫ firstAbove R s ≫ s = nxt R s :=
  calc s° ≫ firstAbove R s ≫ s = nxt R s := by rel_step [firstAbove, nxt, push] (stackNext R s hs hA hH)

/--
warning: #rel_compile: no `Rel.Programs.MonoStack.firstAbove.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.MonoStack.push.den`: simp leaves the run term's side with [Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.MonoStack.nxt.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
-/
#guard_msgs in
#rel_compile prog


