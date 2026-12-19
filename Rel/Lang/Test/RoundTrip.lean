module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! `Λ(R) = (𝟙÷∋)E(R)` (B&dM's definition of the power transpose) on `B = {a,b,c}` as the codes `0 1 2`: both sides'
    rows compared as sets, each set through `elems`. The old file's round trips of the `rel_program` grammar went with
    the old text front end. -/

namespace Rel.Lang.Test.powerDefinition
open Rel Rel.Prog Rel.Prelude

abbrev B : Obj := Obj.long
def B.U : B ⟶ B := range 0 2
def R : B ⟶ B := {(0, 2), (0, 1)}
def lhs : B ⟶ B.L := Λ R ≫ elems
def rhs : B ⟶ B.L := τ ≫ E R ≫ elems

set_option rel_compile.src true
/--
warning: #rel_compile: no `Rel.Lang.Test.powerDefinition.lhs.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.powerDefinition.rhs.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Core.Rel.graph, List.cons, List.nil, Rel.Obj.arr]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.lhs.map Tab.toList).isPerm (← prog.rhs.map Tab.toList))).toOption == some true
#guard (prog.lhs.map (·.toList.isPerm [(0, [1, 2]), (1, []), (2, [])])).toOption == some true

end Rel.Lang.Test.powerDefinition
