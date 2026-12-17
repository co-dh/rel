import Rel.Programs.Prelude.Lean

rel_module

/-! A negative literal at the float atom: `Neg` on its word (`Carrier.f64`), `-0` written `0`. -/

namespace Rel.Lang.TestAtomLit
open Rel Rel.Prog

abbrev F : Obj := .atom .f64
def f : Obj.long ⟶ F := {(0, -0.5), (1, 1.5), (2, -2)}

#rel_compile prog

#guard (prog.f.map Tab.toList).toOption == some [(0, -0.5), (1, 1.5), (2, -2)]

end Rel.Lang.TestAtomLit
