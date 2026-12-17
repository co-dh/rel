import Rel.Programs.Prelude.Lean

/-! The divisions lifted (§e, `binaryL`): an operator with parameters `N ⟶ N` given the families `Rk Sk : K ⟶ N×N`
    runs its body at each key. Each lifted division against the rows worked by hand from its definition, against
    the same division of the fibres unlifted, and against its definition by the rows `∼ ∘ °`.
    A Lean `def rd (R S : N ⟶ N)` takes no family `K ⟶ N × N`: the lifted rows have no rel_module form, so only the
    fibres `R₀ S₀` (key 0) and `R₁ S₁` (key 1) run here; the lifted rows stay below as the expected values. -/

rel_module

namespace Rel.Lang.TestLiftDiv
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 1
def R₀ : N ⟶ N := {(0, 0), (0, 1), (1, 0)}
def S₀ : N ⟶ N := {(0, 0), (1, 1)}
def R₁ : N ⟶ N := {(1, 1)}
def S₁ : N ⟶ N := {(0, 1)}
def rd₀ : N ⟶ N := R₀ / S₀
def rd₁ : N ⟶ N := R₁ / S₁
def ld₀ : N ⟶ N := R₀ \ S₀
def ld₁ : N ⟶ N := R₁ \ S₁
def sd₀ : N ⟶ N := symDiv R₀ S₀
def sd₁ : N ⟶ N := symDiv R₁ S₁
-- the definitions by the rows `∼ ∘ °`: `R/S = ∼((∼R)S°)`, `R\S = ∼(R°(∼S))`, `R ÷ S = R/S ∩ (S/R)°`
def rdRows₀ : N ⟶ N := (R₀ᶜ ≫ S₀°)ᶜ
def rdRows₁ : N ⟶ N := (R₁ᶜ ≫ S₁°)ᶜ
def ldRows₀ : N ⟶ N := (R₀° ≫ S₀ᶜ)ᶜ
def ldRows₁ : N ⟶ N := (R₁° ≫ S₁ᶜ)ᶜ
def sdRows₀ : N ⟶ N := (R₀ᶜ ≫ S₀°)ᶜ ⊓ ((S₀ᶜ ≫ R₀°)ᶜ)°
def sdRows₁ : N ⟶ N := (R₁ᶜ ≫ S₁°)ᶜ ⊓ ((S₁ᶜ ≫ R₁°)ᶜ)°

/--
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rd₀.den`: simp leaves the run term's side with [flip, Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rd₁.den`: simp leaves the run term's side with [flip, Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ld₀.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Obj.atom, Rel, Rel.Obj.El, Rel.Lang.TestLiftDiv.N, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ld₁.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sd₀.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sd₁.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdRows₀.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdRows₁.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ldRows₀.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ldRows₁.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sdRows₀.den`: simp leaves the run term's side with [Rel.Obj.atom, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sdRows₁.den`: simp leaves the run term's side with [Rel.Obj.atom, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
-/
#guard_msgs in
#rel_compile prog

-- compared as sets: `Tab.toList` order is the table's
#guard (prog.rd₀.map (·.toList.isPerm [(0, 0), (0, 1), (1, 0)])).toOption == some true
#guard (prog.rd₁.map (·.toList.isPerm [(0, 1), (1, 0), (1, 1)])).toOption == some true
#guard (prog.ld₀.map (·.toList.isPerm [(1, 0)])).toOption == some true
#guard (prog.ld₁.map (·.toList.isPerm [(0, 0), (0, 1)])).toOption == some true
#guard (prog.sd₀.map (·.toList.isPerm [(1, 0)])).toOption == some true
#guard (prog.sd₁.map (·.toList.isPerm [(0, 1), (1, 0)])).toOption == some true
-- each division against its definition by the rows, by value as a set
#guard [(prog.rd₀, prog.rdRows₀), (prog.rd₁, prog.rdRows₁), (prog.ld₀, prog.ldRows₀), (prog.ld₁, prog.ldRows₁),
    (prog.sd₀, prog.sdRows₀), (prog.sd₁, prog.sdRows₁)].all fun (d, e) =>
  (do pure ((← d.map Tab.toList).isPerm (← e.map Tab.toList))).toOption == some true

-- the lifted rows (no rel_module form, see the header), at `K = 0…1`, `Rk = {(0,(0,0)),(0,(0,1)),(0,(1,0)),(1,(1,1))}`,
-- `Sk = {(0,(0,0)),(0,(1,1)),(1,(0,1))}`:
--   rd(Rk,Sk) = {(0,(0,0)),(0,(0,1)),(0,(1,0)),(1,(0,1)),(1,(1,0)),(1,(1,1))}
--   ld(Rk,Sk) = {(0,(1,0)),(1,(0,0)),(1,(0,1))}
--   sd(Rk,Sk) = {(0,(1,0)),(1,(0,1)),(1,(1,0))}
-- by hand, at key 0: `R₀ 0 = {0,1}`, `R₀ 1 = {0}`, `S₀ 0 = {0}`, `S₀ 1 = {1}`; `a (R/S) c ⟺ S c ⊆ R a`, so `c = 0`
-- takes `a ∈ {0,1}` and `c = 1` takes `a = 0`. At key 1: `R₁ 1 = {1}`, `S₁ 0 = {1}`, `S₁ 1 = ∅`, so `c = 0` takes
-- `a = 1` and `c = 1` every `a`. `b (R\S) c ⟺ R°b ⊆ S°c`; `÷` pairs the equal images (`(R₀,S₀)`: `1 ↦ 0`).

end Rel.Lang.TestLiftDiv
