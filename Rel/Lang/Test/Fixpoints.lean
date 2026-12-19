module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! Fixed points `μX : φ`, `νX : φ`: run against their rounds written out. The programs `closure`, `star`, `infPath`,
    `muArr` are one `rel_module` program (`infPath`'s object is `M`, `muArr`'s `B`); the text checks are in
    `Rel.Lang.Test.FixpointsText`. -/

rel_module

namespace Rel.Lang.Test.fixpoints
open Rel Rel.Prog Rel.Prelude

-- `R*`, the least `X` with `𝟙 ∪ RX ⊑ X`, against the closure written out (`closure`)
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 4
def R : N ⟶ N := {(0, 1), (1, 2), (2, 3)}
def c : N ⟶ N := Core.Rel.mu fun X => 𝟙 ⊔ R ≫ X
def cE : N ⟶ N := {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
-- `R*` (the prelude's `star`) against the hand-written `μ` and its value; `R°*` and `R*°` against its converse; `X`, a
-- name of the program, is not captured by the `μ` of `(R X)*` (`star`)
def X : N ⟶ N := {(3, 4)}
def rs : N ⟶ N := star R
def rcs : N ⟶ N := star R°
def rsc : N ⟶ N := (star R)°
def cc : N ⟶ N := c°
def rx : N ⟶ N := star (R ≫ X)
def rxMu : N ⟶ N := Core.Rel.mu fun Z => 𝟙 ⊔ R ≫ X ≫ Z
def rxE : N ⟶ N := {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (2, 4)}
-- the points with an infinite `R`-path: the rounds from `𝟙` written out, which stop changing at the second (`infPath`)
abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 5
def Rm : M ⟶ M := {(0, 1), (1, 2), (2, 0), (3, 4)}
def v : M ⟶ M := Core.Rel.nu fun X => 𝟙 ⊓ dom (Rm ≫ X)
def x₁ : M ⟶ M := 𝟙 ⊓ dom (Rm ≫ 𝟙)
def x₂ : M ⟶ M := 𝟙 ⊓ dom (Rm ≫ x₁)
def x₃ : M ⟶ M := 𝟙 ⊓ dom (Rm ≫ x₂)
def vE : M ⟶ M := {(0, 0), (1, 1), (2, 2)}
-- `μ` on an array target, its values duplicate-free lists: the unions of the singletons `s`, which stop growing once
-- every set of three is reached; against the two levels of union written out (`muArr`)
abbrev B : Obj := Obj.long
def B.U : B ⟶ B := range 0 2
def s : B ⟶ B.L := (Λ ({(0, 0)} : B ⟶ B) ⊔ Λ ({(0, 1)} : B ⟶ B) ⊔ Λ ({(0, 2)} : B ⟶ B)) ≫ elems
def f : B ⟶ B.L := Core.Rel.mu fun X => s ⊔ ⟨X, X⟩ ≫ cat ≫ setify ≫ elems
def d : B ⟶ B.L := ⟨s, s⟩ ≫ cat ≫ setify ≫ elems
def e : B ⟶ B.L := ⟨d, s⟩ ≫ cat ≫ setify ≫ elems
def sde : B ⟶ B.L := s ⊔ d ⊔ e

/--
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.c.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.rs.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.rcs.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.rsc.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.cc.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.rx.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.rxMu.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.v.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.s.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel, Rel.Obj.set]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.f.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.set, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.d.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.set, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.e.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.set, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.fixpoints.sde.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.set, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.c.map Tab.toList).isPerm (← prog.cE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rs.map Tab.toList).isPerm (← prog.c.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rs.map Tab.toList).isPerm (← prog.cE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rcs.map Tab.toList).isPerm (← prog.cc.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rsc.map Tab.toList).isPerm (← prog.cc.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rx.map Tab.toList).isPerm (← prog.rxMu.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rx.map Tab.toList).isPerm (← prog.rxE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.v.map Tab.toList).isPerm (← prog.x₂.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.x₃.map Tab.toList).isPerm (← prog.x₂.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.v.map Tab.toList).isPerm (← prog.vE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f.map Tab.toList).isPerm (← prog.sde.map Tab.toList))).toOption == some true
/-- info: some [(0, [0]), (0, [0, 1]), (0, [0, 1, 2]), (0, [0, 2]), (0, [1]), (0, [1, 2]), (0, [2]), (1, []), (2, [])] -/
#guard_msgs in
#eval (prog.f.map Tab.toList).toOption

end Rel.Lang.Test.fixpoints
