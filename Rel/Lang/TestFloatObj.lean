import Rel.Programs.Prelude.Lean

rel_module

/-! An object at an atom (`F : Obj := .atom .f64`, design S1) and float words (S2): a literal read at the object it
    is used at, `-0.0` one zero with `0.0`, and the algebra on the stored words. Each old `test` and `print` is a
    definition and a `#guard` on its rows worked by hand. The rows that pin the text front end's atom names and
    literal errors stay in `Rel.Lang.TestFloatObjText`. -/

namespace Rel.Lang.TestFloatObj
open Rel Rel.Prog Rel.Prelude

/-- `sw`, `both`: generic definitions instantiated at `F`. -/
def sw {E L : Obj} (R : E ⟶ L) : L ⟶ E := R°
def both {E L : Obj} (R S : E ⟶ L) : E ⟶ L := R ⊓ S

abbrev F : Obj := .atom .f64
def a : F ⟶ F := {(2.5, 1), (-0.0, 0.0), (1e-3, 1.5e10), (-2.5, 3)}
def b : F ⟶ F := {(2.5, 1.0), (0.0, 0.0), (3, 7)}
def c : F ⟶ F := {(1e-8, 1e21), (0.1, 123.456), (0.3333333333333333, -1.5E-7)}
def aId : F ⟶ F := a ≫ 𝟙
def aDom : F ⟶ F := dom a
def aConv : F ⟶ F := a°
def ab : F ⟶ F := a ≫ b
def aMeet : F ⟶ F := a ⊓ b
def aJoin : F ⟶ F := a ⊔ b
def aSw : F ⟶ F := sw a
def aBoth : F ⟶ F := both a b
-- S3: `plus` and `<` run at f64 (`Rel/Lang/TestFloatArith.lean`)
def x : F ⟶ F := {(2.5, 1)}
def d : F ⟶ F := x ≫ ⟨𝟙, 𝟙⟩ ≫ plus
def l : F ⟶ F := dom x ≫ «<» 𝟙 ≫ dom x
def huge : F ⟶ F := {(1e400, 1)}

/--
error: #rel_compile: `Rel.Lang.TestFloatObj.huge`: '1e400' is not an element of F, an object of f64: it is beyond the range of f64
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.a.den`: simp leaves the run term's side with [Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.aId.den`: simp leaves the run term's side with [Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.aDom.den`: simp leaves the run term's side with [Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.aConv.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.ab.den`: simp leaves the run term's side with [Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.aMeet.den`: simp leaves the run term's side with [Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.aJoin.den`: simp leaves the run term's side with [Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.aSw.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Lang.TestFloatObj.aBoth.den`: simp leaves the run term's side with [Rel.Obj.atom]
-/
#guard_msgs in
#rel_compile prog

-- by hand: `-0.0` is read as `0.0` (one zero), so `a ⊓ b` keeps `(0,0)`; `a ≫ b` joins `a`'s targets `0` and `3` to
-- `b`'s sources
#guard (prog.a.map (·.toList.isPerm [(-2.5, 3.0), (0.0, 0.0), (0.001, 15000000000.0), (2.5, 1.0)])).toOption == some true
#guard (prog.c.map (·.toList.isPerm [(1e-8, 1e21), (0.1, 123.456), (0.3333333333333333, -0.00000015)])).toOption == some true
#guard (do pure ((← prog.aId.map Tab.toList).isPerm (← prog.a.map Tab.toList))).toOption == some true
#guard (prog.aDom.map (·.toList.isPerm [(-2.5, -2.5), (0.0, 0.0), (0.001, 0.001), (2.5, 2.5)])).toOption == some true
#guard (prog.aConv.map (·.toList.isPerm [(0.0, 0.0), (1.0, 2.5), (3.0, -2.5), (15000000000.0, 0.001)])).toOption == some true
#guard (prog.ab.map (·.toList.isPerm [(-2.5, 7.0), (0.0, 0.0)])).toOption == some true
#guard (prog.aMeet.map (·.toList.isPerm [(0.0, 0.0), (2.5, 1.0)])).toOption == some true
#guard (prog.aJoin.map (·.toList.isPerm [(-2.5, 3.0), (0.0, 0.0), (0.001, 15000000000.0), (2.5, 1.0), (3.0, 7.0)])).toOption == some true
#guard (do pure ((← prog.aSw.map Tab.toList).isPerm (← prog.aConv.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.aBoth.map Tab.toList).isPerm (← prog.aMeet.map Tab.toList))).toOption == some true
#guard (prog.d.map (·.toList.isPerm [(2.5, 2.0)])).toOption == some true
#guard (prog.l.map (·.toList.isPerm [])).toOption == some true

end Rel.Lang.TestFloatObj
