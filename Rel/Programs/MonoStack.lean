module public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Lang.Laws.NextGreater public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.Laws.NextGreater @[expose] public section

set_option rel_compile.plan true

/-! # The monotone stack (next greater element)

For a simple injective `s` (a rank to an index, as `iasc` gives), each index of `s` to the index of the first later
rank whose element is above its own: LeetCode 496's next greater element, and the jumps of 975 (`OddEvenJump`). The
specification `firstAbove` is a least later rank; the program `nxt` is q's monotone stack, bound to it by `nxtSpec`. -/

rel_module

namespace Rel.Programs.MonoStack
open Rel Rel.Prog Rel.Prelude

/-- an index -/
abbrev I : Obj := Obj.long
/-- a rank: its own object, since `iasc` gives ranks in `Obj.long` and indices in the column's object -/
abbrev K : Obj := Obj.long

/-- the specification: from a rank, the least later rank whose element under `s` is in `R` from its own -/
def firstAbove (R : I ⟶ I) (s : K ⟶ I) : K ⟶ K := Λ ((· < ·) ⊓ s ≫ R ≫ s°) ≫ est (· < ·)
/-- the monotone stack at `x`: the stack is the set of the visible elements, each in `R` from those nearer; pop the
    tops `t` not in `R` from `x`, record `x` with the `R`-least kept (the top), push `x` -/
def push (R : I ⟶ I) : I × (I.P × (I × I).P) ⟶ I.P × (I × I).P :=
  let up : I × (I.P × (I × I).P) ⟶ I := π₂ ≫ π₁ ≫ elems ≫ ∋ ⊓ π₁ ≫ R
  ⟨Λ (π₁ ⊔ up), Λ (π₂ ≫ π₂ ≫ elems ≫ ∋ ⊔ ⟨π₁, Λ up ≫ est R⟩)⟩
/-- q's `nextBy[r]`: for each element of `s`, the first later element of `s` in `R` from it, by the stack over `s`
    from its end -/
def nxt (R : I ⟶ I) (s : K ⟶ I) : I ⟶ I :=
  ran s ≫ ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ ⦇⟨Λ ⊥, Λ ⊥⟩, push R⦈ʳ ≫ π₂ ≫ elems ≫ ∋)

/-- the suffixes of the list headed by an element in `R` from `x` -/
def cand (R : I ⟶ I) : I × I.L ⟶ I.L := π₂ ≫ suffix ⊓ π₁ ≫ R ≫ («at» 0)°
/-- the first element of the list in `R` from `x`: the head of the longest candidate -/
def firstIn (R : I ⟶ I) : I × I.L ⟶ I := (cand R ⊓ (suffix / cand R)°) ≫ «at» 0
/-- each element of the list to the first later one in `R` from it, read on the suffixes -/
def nextIn (R : I ⟶ I) : I.L ⟶ I × I := suffix ≫ cons° ≫ ⟨π₁, firstIn R⟩
/-- the records of the list, the stack's set: each element in `R` from every earlier one -/
def recs (R : I ⟶ I) : I.L ⟶ I.P := ⦇Λ ⊥, Λ (π₁ ⊔ π₂ ≫ elems ≫ ∋ ⊓ π₁ ≫ R)⦈ʳ

/-- the stack computes the specification, carried from ranks to elements by a simple `s`, for an antisymmetric `R`
    where a popped top answers nobody to its left: `R(z,t)` gives `R(z,y)` or `R(y,t)` (`<`, `≤`, `>`, `≥`) -/
theorem nxtSpec (R : I ⟶ I) (s : K ⟶ I) (hs : s° ≫ s ≤ 𝟙) (hA : R ⊓ R° ≤ 𝟙) (hH : ⟨R, ⊤⟩ ≤ ⟨⊤, R⟩ ⊔ ⊤ ≫ ⟨𝟙, R°⟩) :
    s° ≫ firstAbove R s ≫ s = nxt R s :=
  calc s° ≫ firstAbove R s ≫ s
        = ran s ≫ s° ≫ firstAbove R s ≫ s := by rel_step [] (ranConv s)
    _ = ran s ≫ ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ nextIn R) := by
          rel_step [firstAbove, nextIn, firstIn, cand] (nextInLink R s hs)
    _ = ran s ≫ ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ Λ (nextIn R) ≫ elems ≫ ∋) := by
          rel_step [] (lamEps (nextIn R) (lamFlatEntire rfl (nextIn R)))
    _ = ran s ≫ ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ dom (recs R) ≫ Λ (nextIn R) ≫ elems ≫ ∋) := by
          rel_step [recs] (foldREntire (A := I) (Λ ⊥) (Λ (π₁ ⊔ π₂ ≫ elems ≫ ∋ ⊓ π₁ ≫ R)) (lamLongEntire _)
            (lamLongEntire _))
    _ = ran s ≫ ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ ⟨recs R, Λ (nextIn R)⟩ ≫ π₂ ≫ elems ≫ ∋) := by
          rel_step [] (pairOutr (recs R) (Λ (nextIn R)))
    _ = ran s ≫ ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ ⦇Λ (⊥ : Obj.one ⟶ I) ≫ elems, cons⦈ʳ ≫
          ⟨recs R, Λ (nextIn R)⟩ ≫ π₂ ≫ elems ≫ ∋) := by rel_step [] (foldRId (A := I))
    _ = ran s ≫ ⟨(⊤ : I ⟶ Obj.one), 𝟙⟩ ≫ flat (Λ (⊤ ≫ dom s) ≫ elems ≫ L s ≫ ⦇⟨Λ ⊥, Λ ⊥⟩, push R⦈ʳ ≫ π₂ ≫ elems ≫ ∋) := by
          rel_step [push, recs, nextIn, firstIn, cand] (foldrFusion (stackNil R) (stackCons hA hH))
    _ = nxt R s := by rel_step [nxt] rfl

#rel_compile prog


