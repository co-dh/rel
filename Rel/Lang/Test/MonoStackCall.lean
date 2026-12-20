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

def st : I × (I.P × (I × I).P) ⟶ I.P × (I × I).P := push
def nx (s : I ⟶ I) : I ⟶ I := nxt s

/--
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.st.den`: simp leaves the run term's side with [Rel.Lang.ordRelDen, Bool.true, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Bool.false]
---
warning: #rel_compile: no `Rel.Lang.Test.MonoStackCall.nx.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.ordRelDen, Bool.true, Rel.Lang.estDen, Bool.false]
-/
#guard_msgs in
#rel_compile prog

end Rel.Lang.Test.MonoStackCall
