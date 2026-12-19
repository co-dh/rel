module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

/-! Arc consistency on `y = x²` with both arcs, `x → y` by `sq` and `y → x` by `sq°`: a two-element object
    `V = {x, y}` (element `i` is the code `i`) end to end. -/

rel_module

namespace Rel.Lang.Test.square

open Rel Rel.Prog

abbrev V : Obj := Obj.long
def V.U : V ⟶ V := range 0 1
abbrev V.x : V.El := 0
abbrev V.y : V.El := 1
abbrev D : Obj := Obj.long
def D.U : D ⟶ D := range 0 9

def A : V ⟶ V := {(V.x, V.y)}
def Ac : V ⟶ V := A°
def sq : D ⟶ D := {(0,0),(1,1),(2,4),(3,9)}
def sqc : D ⟶ D := sq°
def s : V ⟶ D := V.U ≫ ⊤ ≫ D.U
def z : V ⟶ D := Core.Rel.nu fun Z => s ⊓ A \ (Z ≫ sq) ⊓ Ac \ (Z ≫ sqc)

-- the den simp set does not close the left division (`A \ (Z ≫ sq)`, as SudokuAC's `s₀`): `z` runs, its soundness unproved
/--
warning: #rel_compile: no `Rel.Lang.Test.square.z.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen]
-/
#guard_msgs in
#rel_compile prog

#guard match prog.z with
  | .ok t => let e : List (V.El × D.El) := [(V.x,0),(V.x,1),(V.x,2),(V.x,3),(V.y,0),(V.y,1),(V.y,4),(V.y,9)]
    t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false

end Rel.Lang.Test.square
