module public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Programs.MonoStack public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.MonoStack @[expose] public section

/-! A program calls another `rel_module`'s definitions at its own objects: `MonoStack.I` is `Obj.long`, and so is
this program's `I`, which has a universe besides (`I.U`). -/

rel_module

namespace Rel.Lang.Test.MonoStackCall
open Rel Rel.Prog Rel.Prelude Rel.Programs.MonoStack

/-- an index with a universe -/
abbrev I : Obj := Obj.long
def I.U : I ⟶ I := range 0 5

def st : I × (I.P × (I × I).P) ⟶ I.P × (I × I).P := push (· < ·)
def nx (s : I ⟶ I) : I ⟶ I := nxt (· < ·) s

-- `2 2 1 3` with a repeated element: q's `nextBy` gives `3 3 3 0N` for `<`, `2 3 3 0N` for `≤`, `1 1 0N 0N` for `>`
def t0 : I ⟶ I := {(0, 2), (1, 2), (2, 1), (3, 3)}
def specLt : I ⟶ I := t0° ≫ firstAbove (· < ·) t0 ≫ t0
def progLt : I ⟶ I := nxt (· < ·) t0
def specLe : I ⟶ I := t0° ≫ firstAbove (· ≤ ·) t0 ≫ t0
def progLe : I ⟶ I := nxt (· ≤ ·) t0
def specGt : I ⟶ I := t0° ≫ firstAbove (· > ·) t0 ≫ t0
def progGt : I ⟶ I := nxt (· > ·) t0
-- `2 2`: the first `2` has no later element above it, and the second `2` at or above it
def t1 : I ⟶ I := {(0, 2), (1, 2)}
def progLt1 : I ⟶ I := nxt (· < ·) t1
def progLe1 : I ⟶ I := nxt (· ≤ ·) t1

/--
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.st.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.nx.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.true, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.specLt.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLt.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.specLe.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Bool.false, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLe.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.false, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.specGt.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progGt.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLt1.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLe1.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.false, Rel.Lang.estDen]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.specLt.map Tab.toList).toOption == some [(1, 3), (2, 3)]
#guard (prog.progLt.map Tab.toList).toOption == some [(1, 3), (2, 3)]
#guard (prog.specLe.map Tab.toList).toOption == some [(1, 3), (2, 2), (2, 3)]
#guard (prog.progLe.map Tab.toList).toOption == some [(1, 3), (2, 2), (2, 3)]
#guard (prog.specGt.map Tab.toList).toOption == some [(2, 1)]
#guard (prog.progGt.map Tab.toList).toOption == some [(2, 1)]
#guard (prog.progLt1.map Tab.toList).toOption == some []
#guard (prog.progLe1.map Tab.toList).toOption == some [(2, 2)]

end Rel.Lang.Test.MonoStackCall
