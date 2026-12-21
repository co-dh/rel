module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! A `ν` whose body `s ∩ (t ∩ (A\(Z e)))` has a second conjunct `t` free of the variable besides `s`, with
    `s ⋢ t`: its fixed point is below both, whichever way the conjuncts are nested. -/

rel_module

namespace Rel.Lang.TestArcs
open Rel Rel.Prog Rel.Prelude

-- ⟦z⟧ = gfp below s ∩ t, t keeping y ∈ {0,2}. (v,d) ∈ A\(Z e) iff ∀w. w A v ⇒ (w,d) ∈ Z, so A = {(y,x)} needs
-- (y,d) ∈ Z at x: x ∈ {0,2}, and {(x,0),(x,2),(y,0),(y,2)} is a fixed point. With t lost the seed is s = ⊤, where
-- the arc removes nothing: all 6 rows. z₁ nests t with the arc, z₂ puts it last, z₃ names s ∩ t.
/-- `obj V = {x,y}`: the codes 0 1 -/
abbrev V : Obj := Obj.long
def V.U : V ⟶ V := range 0 1
abbrev V.x : V.El := 0
abbrev V.y : V.El := 1
abbrev D : Obj := Obj.long
def D.U : D ⟶ D := range 0 2
def A : V ⟶ V := {(V.y, V.x)}
def e : D ⟶ D := {(0, 0), (1, 1), (2, 2)}
def s : V ⟶ D := V.U ≫ ⊤ ≫ D.U
def t : V ⟶ D := {(V.x, 0), (V.x, 1), (V.x, 2), (V.y, 0), (V.y, 2)}
def st : V ⟶ D := s ⊓ t
def uV : V ⟶ V := V.U
def uD : D ⟶ D := D.U
def z₁ : V ⟶ D := Core.Rel.nu fun Z => s ⊓ (t ⊓ V.U ≫ (A \ (Z ≫ e)) ≫ D.U)
def z₂ : V ⟶ D := Core.Rel.nu fun Z => s ⊓ V.U ≫ (A \ (Z ≫ e)) ≫ D.U ⊓ t
def z₃ : V ⟶ D := Core.Rel.nu fun Z => st ⊓ V.U ≫ (A \ (Z ≫ e)) ≫ D.U

#rel_compile prog

/-- info: some [(0, 0), (0, 2), (1, 0), (1, 2)] -/
#guard_msgs in
#eval (prog.z₁.map Tab.toList).toOption
/-- info: some [(0, 0), (0, 2), (1, 0), (1, 2)] -/
#guard_msgs in
#eval (prog.z₂.map Tab.toList).toOption
#guard (prog.z₁.map Tab.toList).toOption == some [(V.x, 0), (V.x, 2), (V.y, 0), (V.y, 2)]
#guard (prog.z₂.map Tab.toList).toOption == some [(V.x, 0), (V.x, 2), (V.y, 0), (V.y, 2)]
#guard (prog.z₁.map Tab.toList).toOption == (prog.z₃.map Tab.toList).toOption

end Rel.Lang.TestArcs
