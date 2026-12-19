module

public import Rel.Lang.RelCompile
public import Rel.Programs.Detab
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Detab
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

namespace Rel.Programs.Detab
open Rel Rel.Prog Rel.Prelude
variable {A F G : Obj}

/--
error: #rel_compile: `Rel.Programs.Detab.R`: the lazy converse of a row, R° reads R on its source's universe: [Ch] has no universe; compose a set of its elements before it (§a)
---
warning: #rel_compile: no `Rel.Programs.Detab.e.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.Detab.S.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.B.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.blanks.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.w.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Detab.step.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.Detab.detab.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.C.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.H.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.D.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.h.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.Detab.k.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Detab.tc.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.Detab.count.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair]
---
warning: #rel_compile: no `Rel.Programs.Detab.col.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair]
---
warning: #rel_compile: no `Rel.Programs.Detab.tbc.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.Detab.g.den`: simp leaves the run term's side with [Rel.Obj.arr]
---
warning: #rel_compile: no `Rel.Programs.Detab.op.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.Detab.triple.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.entab.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.xDetab.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.Detab.xEntab.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.Detab.pEntab.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.Detab.qEntab.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.Detab.yEntab.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.Detab.dRound.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.Detab.kTop.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Detab

-- the note's run: detab expands the tab to the stop at column 4, entab gives it back
#guard match prog.xDetab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.b, Ch.BL, Ch.BL, Ch.c, Ch.BL, Ch.d])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
#guard match prog.xEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.b, Ch.TB, Ch.c, Ch.BL, Ch.d])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
-- each candidate's entab: blanks up to a tab stop become a tab, the shortest preimage the old spec rows printed
#guard match prog.pEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.TB])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
#guard match prog.qEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.a, Ch.a, Ch.a, Ch.TB, Ch.a])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
#guard match prog.yEntab with
  | .ok t => let e : List (Unit × List Ch.El) := [((), [Ch.TB, Ch.BL])]; t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false
-- detab after entab is 𝟙 on detab's outputs: every row of D ≫ entab ≫ detab is a pair (s, s)
#guard match prog.dRound with
  | .ok t => !t.toList.isEmpty && t.toList.all fun (s, s') => s == s'
  | .error _ => false
-- a column's successor stays in `Col`'s universe 0…24: no 25
#guard (prog.kTop.map Tab.toList).toOption == some [((), 24)]


end Rel.Programs.Detab
