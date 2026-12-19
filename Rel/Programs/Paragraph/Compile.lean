module public import Rel.Lang.RelCompile
public import Rel.Programs.Paragraph
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Lang.Laws.FoldUP public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Paragraph public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.Laws.FoldUP @[expose] public section

namespace Rel.Programs.Paragraph
open Rel Rel.Prog Rel.Prelude
variable {W : Obj}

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
#rel_compile prog from Rel.Programs.Paragraph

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
