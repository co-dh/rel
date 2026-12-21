module public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

/-! `Λ(R) = (𝟙÷∋)E(R)` (B&dM's definition of the power transpose) on `B = {a,b,c}` as the codes `0 1 2`: both sides'
    rows compared as sets, each set through `elems`. The old file's round trips of the `rel_program` grammar went with
    the old text front end. -/

namespace Rel.Lang.Test.powerDefinition
open Rel Rel.Prog Rel.Prelude

abbrev B : Obj := Obj.long
def B.U : B ⟶ B := range 0 2
def R : B ⟶ B := {(0, 2), (0, 1)}
def lhs : B ⟶ B.L := B.U ≫ Λ R ≫ elems
def rhs : B ⟶ B.L := B.U ≫ τ ≫ E R ≫ elems

#rel_compile prog

#guard (do pure ((← prog.lhs.map Tab.toList).isPerm (← prog.rhs.map Tab.toList))).toOption == some true
#guard (prog.lhs.map (·.toList.isPerm [(0, [1, 2]), (1, []), (2, [])])).toOption == some true

end Rel.Lang.Test.powerDefinition
