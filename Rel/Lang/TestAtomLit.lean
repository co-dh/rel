module   public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! A negative literal at the float atom: `Neg` on its word (`Carrier.f64`), `-0` written `0`; a Char literal at the
    `char` atom, its byte, alone and in a text `[C]`. -/

namespace Rel.Lang.TestAtomLit
open Rel Rel.Prog

abbrev F : Obj := .atom .f64
def f : Obj.long ⟶ F := {(0, -0.5), (1, 1.5), (2, -2)}
abbrev C : Obj := .atom .char
def c : Obj.long ⟶ C := {(0, 'a'), (1, ',')}
def s : Obj.long ⟶ C.L := {(0, ['a', ',', 'b']), (1, [])}

/--
warning: #rel_compile: no `Rel.Lang.TestAtomLit.c.den`: simp leaves the run term's side with [Rel.Obj.atom, UInt8.instOfNat]
---
warning: #rel_compile: no `Rel.Lang.TestAtomLit.s.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Obj.arr, UInt8.instOfNat]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.f.map Tab.toList).toOption == some [(0, -0.5), (1, 1.5), (2, -2)]
#guard (prog.c.map Tab.toList).toOption == some [(0, 97), (1, 44)]
#guard (prog.s.map Tab.toList).toOption == some [(0, [97, 44, 98]), (1, [])]

end Rel.Lang.TestAtomLit
