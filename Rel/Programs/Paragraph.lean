import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.FoldUP

/-! # The paragraph problem (B&dM §8.5)

Companion §8.5 (para-defn, PDF pp.98-101; B&dM pp.207-210): a paragraph is a non-empty array of lines, a line a
non-empty array of words, built word by word by the fold over `F(X) = W + W × X` (`Row.α = [wrap, cons]` on `W.L⁺`).
The specification step puts each word on a new line or glues it in front of the first line, when that line fits. -/

rel_module

namespace Rel.Programs.Paragraph
open Rel Rel.Prog Rel.Prelude

variable {W : Obj}

/-- a line: a non-empty array of words -/
abbrev Line (W : Obj) : Obj := W.L⁺
/-- a paragraph: a non-empty array of lines -/
abbrev Para (W : Obj) : Obj := (Line W).L⁺

/-- para-defn: `start ≜ wrap wrap`, the one-line one-word paragraph `[[a]]` (`wrap = inl α`) -/
def start : W ⟶ Para W := inl ≫ Row.α ≫ inl ≫ Row.α
/-- para-defn: `new ≜ (wrap × 𝟙) cons`, the word on a new line in front (`cons = inr α`) -/
def new : W × Para W ⟶ Para W := ((inl ≫ Row.α) × 𝟙) ≫ inr ≫ Row.α
/-- para-defn: `glue (a, xs) = [[a] ⧺ head xs] ⧺ tail xs`, the word in front of the first line: `α°` splits the
    paragraph into its one line (`inl`) or its first line and the rest (`inr`) -/
def glue : W × Para W ⟶ Para W :=
  ⟨π₁, π₂ ≫ Row.α° ≫ inl°⟩ ≫ inr ≫ Row.α ≫ inl ≫ Row.α ⊔
    ⟨π₁, π₂ ≫ Row.α° ≫ inr°⟩ ≫ ⟨⟨π₁, π₂ ≫ π₁⟩ ≫ inr ≫ Row.α, π₂ ≫ π₂⟩ ≫ inr ≫ Row.α

/-- para-defn: `head`, the first line of a paragraph: `α°` splits it into its one line (`inl`) or its first line and
    the rest (`inr`) -/
def head : Para W ⟶ Line W := Row.α° ≫ [𝟙, π₁]

/-- para-defn: the specification step `[start, new ∪ glue (ok w)]`, at any test `ok` of the first line -/
def spec (ok : Para W ⟶ Para W) : Obj.F W (Para W) ⟶ Para W := [start, new ⊔ glue ≫ ok]

/-- companion para-body-split (p.100; B&dM p.210): the thinned step `cpL ⟨list [start, new], list [start, glue]
    filter ok⟩ merge(⊤) thinL(Q)`: every candidate paragraph with the word on a new line or glued in front, those
    whose first line fits, thinned by `Q` (`merge ⊤` keeps both lists, as `P ≜ ⊤` sorts nothing). -/
def step (ok Q : Para W ⟶ Para W) : Obj.F W (Para W).L ⟶ (Para W).L :=
  (Rel.Lang.listPlusCp W).cpL ≫ ⟨L [start, new], L [start, glue] ≫ filter ok⟩ ≫ merge ⊤ ≫ thinL Q

/-- para-defn: the program, the thinned fold minimised by `R` (`minL(R) = setify est(R)`) -/
def paragraph (ok Q R : Para W ⟶ Para W) : W.L⁺ ⟶ Para W := ⦇step ok Q⦈ ≫ setify ≫ est R

end Rel.Programs.Paragraph
