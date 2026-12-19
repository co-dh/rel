module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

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
def s : V ⟶ D := ⊤
def t : V ⟶ D := {(V.x, 0), (V.x, 1), (V.x, 2), (V.y, 0), (V.y, 2)}
def st : V ⟶ D := s ⊓ t
def uV : V ⟶ V := 𝟙
def uD : D ⟶ D := 𝟙
def z₁ : V ⟶ D := Core.Rel.nu fun Z => s ⊓ (t ⊓ A \ (Z ≫ e))
def z₂ : V ⟶ D := Core.Rel.nu fun Z => s ⊓ A \ (Z ≫ e) ⊓ t
def z₃ : V ⟶ D := Core.Rel.nu fun Z => st ⊓ A \ (Z ≫ e)

/--
warning: #rel_compile: no `Rel.Lang.TestArcs.s.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestArcs.st.den`: simp leaves the run term's side with [Rel.Obj.atom, Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestArcs.uV.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestArcs.uD.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestArcs.z₁.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.ldivDen]
---
warning: #rel_compile: no `Rel.Lang.TestArcs.z₂.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.ldivDen]
---
warning: #rel_compile: no `Rel.Lang.TestArcs.z₃.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.ldivDen]
-/
#guard_msgs in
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
