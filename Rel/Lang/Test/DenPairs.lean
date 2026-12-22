module public import Rel.Programs.Prelude.Lean.Compile public import Rel.Lang.Test.PairsHere public meta import Rel.Lang.Test.PairsHere public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section
set_option rel_compile.plan true

rel_module

/-! The program `#rel_den` is tested on (`Test.DenRead`, `Test.DenReuse`, `Test.DenCross`): `#rel_compile` states no pair `x.rel`,
    `x.den` of its own, only each Lean definition's `x.den`. -/

namespace Rel.Lang.Test.DenPairs
open Rel Rel.Prog

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
def a : Obj.one ⟶ N := {((), 1)}
def step : N ⟶ N := {(1, 2), (2, 3)}
def twice (R : N ⟶ N) : N ⟶ N := R ≫ R
/-- called by `Test.DenCross` alone: two modules of the package cannot both state one pair -/
def thrice (R : N ⟶ N) : N ⟶ N := R ≫ R ≫ R
/-- its planned term calls `twice` alone: `a` and `step` are tables in it -/
def two : Obj.one ⟶ N := a ≫ twice step
def three : Obj.one ⟶ N := two ≫ step
/-- read by nothing below -/
def other : N ⟶ N := N.U ≫ (step ⊔ 𝟙)

#rel_compile prog

#guard (prog.two.map (·.toList)).toOption == some [((), 3)]

/-- info: -/
#guard_msgs in
#pairs_here prog

end Rel.Lang.Test.DenPairs
