import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean.Compile
import Rel.Lang.Laws.FoldUP

/-! # The paragraph problem (B&dM §8.5)

Companion §8.5 (para-defn, PDF pp.98-101; B&dM pp.207-210): a paragraph is a non-empty array of lines, a line a
non-empty array of words, built word by word by the fold over `F(X) = W + W × X` (`Row.α = [wrap, cons]` on `W.L⁺`).
The specification step puts each word on a new line or glues it in front of the first line, when that line fits.
The book's instance reads the word lengths `len`, `width`, `waste`, `ok`, `R`, `Q` as Rel words over `Obj.long`;
`ParagraphDen` proves para-mono at their integer readings `widthZ`, `wasteZ`, `okZ`, `RZ`, `QZ`. -/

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
  cpF ≫ ⟨L [start, new], L [start, glue] ≫ filter ok⟩ ≫ merge ⊤ ≫ thinL Q

/-- para-defn: the program, the thinned fold minimised by `R` (`minL(R) = setify est(R)`) -/
def paragraph (ok Q R : Para W ⟶ Para W) : W.L⁺ ⟶ Para W := ⦇step ok Q⦈ ≫ setify ≫ est R

/-! ## The book's instance (freyd `run_paragraph`): words of lengths 1, 2, 1, 3 at line width 5 -/

/-- word lengths, widths and wastes: a signed `long` (owner R), as knapsack's -/
abbrev Num : Obj := Obj.long
def Num.U : Num ⟶ Num := range 0 60
/-- a word, by its number -/
abbrev Word : Obj := Obj.long
/-- the words 0 1 2 3, listed ascending by `Λ` (one instance, so its object is `1`) -/
def X : Obj.one ⟶ Word.L⁺ := Λ ({((), 0), ((), 1), ((), 2), ((), 3)} : Obj.one ⟶ Word) ≫ elems ≫ toNonEmpty
/-- the length of each word -/
def len : Word ⟶ Num := {(0, 1), (1, 2), (2, 1), (3, 3)}
def zero : Obj.one ⟶ Num := {((), 0)}
def one : Obj.one ⟶ Num := {((), 1)}
/-- the line width -/
def w : Obj.one ⟶ Num := {((), 5)}

/-- para-defn: `width ≜ ⦇[len, (len × 𝟙) plus succ]⦈`, the words' lengths plus one space between neighbours -/
def width : Line Word ⟶ Num := ⦇[len, (len × 𝟙) ≫ plus ≫ ⟨𝟙, ⊤ ≫ one⟩ ≫ plus]⦈
/-- para-defn: `white w ≜ sqr (w − ·)`, the square of a line's slack -/
def white : Num ⟶ Num := ⟨⊤ ≫ w, 𝟙⟩ ≫ minus ≫ ⟨𝟙, 𝟙⟩ ≫ Row.times
/-- para-defn: `waste w ≜ init list(white w) collect` as the fold over the lines: the last line wastes nothing -/
def waste : Para Word ⟶ Num := ⦇[⊤ ≫ zero, ((width ≫ white) × 𝟙) ≫ plus]⦈
/-- para-defn: `ok w`, the first line fits -/
def ok : Para Word ⟶ Para Word := dom (head ≫ width ≫ leq Num.U ≫ w°)
/-- para-defn: `R ≜ waste ≤ waste°`, no more wasteful; a spec word: `waste°` runs only tested on the pairs `est`
    and `thinL` meet, so `R` alone has no table and each use reads its body -/
noncomputable def R : Para Word ⟶ Para Word := waste ≫ leq Num.U ≫ waste°
/-- para-defn: `Q ≜ R ∩ head head°`, no more wasteful with the same first line; a spec word, as `R` -/
noncomputable def Q : Para Word ⟶ Para Word := R ⊓ head ≫ head°

/-- the specification at the book's data: a least wasteful paragraph whose first lines fit -/
def s : Obj.one ⟶ Para Word := Λ (X ≫ ⦇spec ok⦈) ≫ est R
/-- the program at the book's data -/
def para : Obj.one ⟶ Para Word := X ≫ paragraph ok Q R

/-! ## Each word at the book's data

`R` and `Q` are spec words (`noncomputable`): `waste°`, the converse of a fold, runs only tested on the pairs `est` and
`thinL` meet, so neither has a table of its own; `s` and `para` read their bodies at those uses and run. -/

/-- the word lengths of `X` -/
def lens : Obj.one ⟶ Num.L := X ≫ toList ≫ L len
/-- the width of the one line holding every word -/
def widthX : Obj.one ⟶ Num := X ≫ width
/-- every paragraph of `X`, fitting or not -/
def paras : Obj.one ⟶ Para Word := X ≫ ⦇spec 𝟙⦈
/-- each paragraph with its waste -/
def wastes : Obj.one ⟶ Para Word × Num := paras ≫ ⟨𝟙, waste⟩
/-- the paragraphs whose first line fits -/
def fits : Obj.one ⟶ Para Word := paras ≫ ok
/-- the thinned fold at the book's words, `Q = 𝟙`: every paragraph whose lines all fit -/
def steps : Obj.one ⟶ (Para Word).L := X ≫ ⦇step ok 𝟙⦈
/-- the white space of a line of width 1 -/
def white1 : Obj.one ⟶ Num := one ≫ white

/--
warning: #rel_compile: no `Rel.Programs.Paragraph.new.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.spec.den`: simp leaves the run term's side with [Rel.Obj.sum, Rel.Core.Rel.rpair, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.step.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Prod.mk, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.filter, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, List.merge, True, instDecidableTrue, Rel.Rep.thinLDen, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.paragraph.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Prod.mk, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.filter, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, List.merge, True, instDecidableTrue, Rel.Rep.thinLDen, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.width.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.white.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.waste.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.ok.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.Paragraph.s.den`: simp leaves the run term's side with [Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.para.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.filter, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, List.merge, True, instDecidableTrue, Rel.Rep.thinLDen, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.widthX.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.paras.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.Paragraph.wastes.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.fits.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.Paragraph.steps.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.filter, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, List.merge, True, instDecidableTrue, Rel.Rep.thinLDen, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Programs.Paragraph.white1.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.lens.map Tab.toList).toOption == some [((), [1, 2, 1, 3])]
#guard (prog.widthX.map Tab.toList).toOption == some [((), 10)]
#guard (prog.wastes.map (·.toList.map (·.2.2))).toOption == some [41, 25, 17, 16, 17, 1, 0]
#guard (prog.fits.map (·.toList.map fun r => r.2.1.map (·.1))).toOption ==
  some [[[0], [1], [2], [3]], [[0], [1], [2, 3]], [[0], [1, 2], [3]], [[0], [1, 2, 3]], [[0, 1], [2], [3]], [[0, 1], [2, 3]]]
#guard (prog.white1.map Tab.toList).toOption == some [((), 16)]
-- para-defn at the book's data: the least wasteful paragraph whose lines fit, waste 1, and the specification's
#guard (prog.para.map (·.toList.map fun r => r.2.1.map (·.1))).toOption == some [[[0, 1], [2, 3]]]
#guard (do let a ← prog.s; let b ← prog.para; pure (a.toList == b.toList)) == .ok true
#guard (prog.steps.map (·.toList.map fun r => r.2.map fun p => p.1.map (·.1))).toOption ==
  some [[[[0], [1], [2], [3]], [[0], [1], [2, 3]], [[0], [1, 2], [3]], [[0, 1], [2], [3]], [[0, 1], [2, 3]]]]

end Rel.Programs.Paragraph
