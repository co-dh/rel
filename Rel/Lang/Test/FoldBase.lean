module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

/-! The base of a fold is the relation literal `{(∗,0)} : 1 ⟶ V` (B10c: `length`, `sum` as prelude text): the object
    variable `β` is a number object, its universe the constant's argument, so `sm` at `0…5` is cut to it. -/

rel_module

namespace Rel.Lang.Test.foldBase
open Rel Rel.Prog Rel.Prelude

def len {A B : Obj} [OfNat B.El 0] (U : B ⟶ B) : A.L ⟶ B := ⦇{((), 0)}, π₁ ≫ succ U⦈
def sm {B : Obj} [OfNat B.El 0] : B.L ⟶ B := ⦇{((), 0)}, plus⦈
abbrev N : Obj := Obj.long
abbrev P : Obj := Obj.long
def P.U : P ⟶ P := range 0 5
abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range (-3) 3
abbrev F : Obj := .atom .f64
def x : N ⟶ N.L := {(0, [1, 2, 3]), (1, [5, -7])}
def z : N ⟶ P.L := {(0, [1, 2]), (1, [4, 3])}
def m : N ⟶ M.L := {(0, [3, 3, -3]), (1, [1, 2])}
def f : N ⟶ F.L := {(0, [1.5, 2.5])}
def a1 : N ⟶ N := x ≫ len 𝟙
def a2 : N ⟶ N := x ≫ sm
def a3 : N ⟶ P := z ≫ sm
def a4 : N ⟶ P := z ≫ len P.U
def a6 : N ⟶ M := m ≫ sm
def a7 : N ⟶ F := f ≫ sm
def b1 : N ⟶ M := m ≫ sum

/--
warning: #rel_compile: no `Rel.Lang.Test.foldBase.a3.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.foldBase.a6.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, Int.le, Int.neg, Int, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.foldBase.b1.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, Int.le, Int.neg, Int, instOfNat, Int64.toInt, Prod.snd]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.a1.map Tab.toList).toOption == some [(0, 3), (1, 2)]
#guard (prog.a2.map Tab.toList).toOption == some [(0, 6), (1, -2)]
#guard (prog.a3.map Tab.toList).toOption == some [(0, 3)]
#guard (prog.a4.map Tab.toList).toOption == some [(0, 2), (1, 2)]
#guard (prog.a6.map Tab.toList).toOption == some [(1, 3)]
#guard (prog.a7.map Tab.toList).toOption == some [(0, 4.0)]
#guard (prog.b1.map Tab.toList).toOption == (prog.a6.map Tab.toList).toOption

end Rel.Lang.Test.foldBase
