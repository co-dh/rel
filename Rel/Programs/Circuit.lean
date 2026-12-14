import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

/-! # A full adder

AIMA §8.4.2's one-bit full adder C1. Its three inputs are one array of three bits: the first, second and third
input are the elements at positions `0`, `1`, `2`. -/

rel_module

namespace Rel.Programs.circuit
open Rel Rel.Prog Rel.Prelude

/-- a bit -/
abbrev B : Obj := Obj.long
def B.U : B ⟶ B := range 0 1
/-- the two bits, as a relation -/
def bits : B ⟶ B := {(0, 0), (1, 1)}

-- the note writes ⊕ for xor; ⊕ is the sum of relations here, so xor is an ordinary definition
/-- xor: 1 where the inputs differ -/
def xor : B × B ⟶ B := {((0, 0), 0), ((0, 1), 1), ((1, 0), 1), ((1, 1), 0)}
/-- and: 1 where both are 1 -/
def «∧» : B × B ⟶ B := {((0, 0), 0), ((0, 1), 0), ((1, 0), 0), ((1, 1), 1)}
/-- or: 1 where one is 1 -/
def «∨» : B × B ⟶ B := {((0, 0), 0), ((0, 1), 1), ((1, 0), 1), ((1, 1), 1)}

-- an array has no universe, so the adder's inputs are built: every bit put in front of each array, three times
-- from the empty one, gives the eight arrays of three bits
/-- each element of `U` put in front -/
def ins {A : Obj} (U : A ⟶ A) : A.L ⟶ A.L := ⟨⊤ ≫ U, 𝟙⟩ ≫ cons
/-- the adder's inputs: the arrays of three bits -/
def I : B.L ⟶ B.L := ran (({((), ())} : Obj.one ⟶ Obj.one) ≫ nil ≫ ins bits ≫ ins bits ≫ ins bits)
/-- the first two inputs -/
def q {A : Obj} : A.L ⟶ A × A := ⟨«at» 0, «at» 1⟩
/-- their xor, and the third input -/
def x₂ : B.L ⟶ B × B := ⟨q ≫ xor, «at» 2⟩
/-- (sum, carry) -/
def add : B.L ⟶ B × B := I ≫ ⟨x₂ ≫ xor, ⟨q ≫ «∧», x₂ ≫ «∧»⟩ ≫ «∨»⟩
/-- the point (0,1) at the bit 0 -/
def p : B ⟶ B × B := ⟨{(0, 0)}, {(0, 1)}⟩
/-- the inputs giving sum 0, carry 1 -/
def answer : B.L ⟶ B := add ≫ p°

-- the den simp set does not yet reach `at` (`atOn`) and `ran` of a list literal: these five run unproved, pinned here
/--
warning: #rel_compile: no `Rel.Programs.circuit.I.den`: simp leaves the run term's side with [Rel.Obj.arr, Prod, Rel.Core.Rel.graph, List.cons, Prod.fst, Prod.snd, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.circuit.q.den`: simp leaves the run term's side with [Relation.Comp, Prod, Rel.Dep.Carrier, Rel.QAtomicType.i64, Eq, Top.top, Pi.instTopForall, Rel.Obj.arr, Rel.Obj.atom, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Singleton.singleton, Rel, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.circuit.x₂.den`: simp leaves the run term's side with [Eq, Top.top, Pi.instTopForall, Rel.Obj.El, Rel.Obj.arr, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Singleton.singleton, Rel, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.circuit.add.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.Rel.graph, List.cons, Prod.fst, Prod.snd, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.circuit.answer.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.Rel.graph, List.cons, Prod.fst, Prod.snd, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Int64, Int64.instOfNat, Rel.Lang.atOn]
-/
#guard_msgs in
#rel_compile prog

-- query 6: the inputs giving sum 0, carry 1
-- row order is not part of a relation: the rows compare as sets
#guard (prog.answer.map Tab.toList).toOption.any fun l => l.length == 3 && [(([0, 1, 1] : List Int64), (0 : Int64)), ([1, 0, 1], 0), ([1, 1, 0], 0)].all l.contains
-- the adder's truth table, (a b c, (sum, carry))
#guard (prog.add.map Tab.toList).toOption.any fun l => l.length == 8 && [(([0, 0, 0] : List Int64), ((0 : Int64), (0 : Int64))), ([0, 0, 1], (1, 0)),
  ([0, 1, 0], (1, 0)), ([0, 1, 1], (0, 1)), ([1, 0, 0], (1, 0)), ([1, 0, 1], (0, 1)), ([1, 1, 0], (0, 1)), ([1, 1, 1], (1, 1))].all l.contains
example := xor.den
example := p.den

end Rel.Programs.circuit
