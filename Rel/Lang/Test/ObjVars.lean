module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! Object variables (§e), from `Test/Folds`' `objVars`: `uq {A B} (R : A ⟶ B)` at `X ⟶ N` and at `N ⟶ X`
    against the ground copies `uX`, `uN`; and `d {A} (R : A ⟶ A)` given the family `Fm : K ⟶ X×X`, `d⟪Fm⟫`, against
    `d` of each fibre. `X = {A,B,C}`, `N = {x,y,z}` as the codes `0 1 2`. -/

rel_module

namespace Rel.Lang.Test.objVars
open Rel Rel.Prog Rel.Prelude

abbrev X : Obj := Obj.long
def X.U : X ⟶ X := range 0 2
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 2
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
def uq {A B : Obj} (R : A ⟶ B) : A ⟶ B := R ⊓ (R° \ 𝟙)
def uX (R : X ⟶ N) : X ⟶ N := R ⊓ (R° \ 𝟙)
def uN (R : N ⟶ X) : N ⟶ X := R ⊓ (R° \ 𝟙)
def R₁ : X ⟶ N := {(0, 0), (0, 1), (1, 2)}
def R₂ : N ⟶ X := {(0, 0), (1, 1), (1, 2), (2, 2)}
def a₁ : X ⟶ N := uq R₁
def b₁ : X ⟶ N := uX R₁
def a₂ : N ⟶ X := uq R₂
def b₂ : N ⟶ X := uN R₂
def d {A : Obj} (R : A ⟶ A) : A ⟶ A := R ⊓ (R° \ 𝟙)
def F₀ : X ⟶ X := {(0, 1), (0, 2)}
def F₁ : X ⟶ X := {(0, 1), (1, 2)}
def F₂ : X ⟶ X := {(0, 0), (1, 0), (1, 1), (2, 0)}
def Fm : K ⟶ X × X := {(0, (0, 1)), (0, (0, 2)), (1, (0, 1)), (1, (1, 2)), (2, (0, 0)), (2, (1, 0)), (2, (1, 1)), (2, (2, 0))}
def dF : K ⟶ X × X := d⟪Fm⟫
def d₀ : X ⟶ X := d F₀
def d₁ : X ⟶ X := d F₁
def d₂ : X ⟶ X := d F₂

/--
warning: #rel_compile: no `Rel.Lang.Test.objVars.uq.den`: simp leaves the run term's side with [Relation.Comp, Prod, Rel.Core.Rel.rpair, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.uX.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.uN.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.a₁.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.b₁.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.a₂.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.b₂.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.d.den`: simp leaves the run term's side with [Relation.Comp, Prod, Rel.Core.Rel.rpair, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.dF.den`: simp leaves the run term's side with [SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Relation.Comp, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.d₀.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.d₁.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.objVars.d₂.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
-/
#guard_msgs in
#rel_compile prog

-- `B` alone reaches `z`; `x` and `z` each have one source in `R₂`
#guard (do pure ((← prog.a₁.map Tab.toList).isPerm (← prog.b₁.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.a₂.map Tab.toList).isPerm (← prog.b₂.map Tab.toList))).toOption == some true
#guard (prog.a₁.map Tab.toList).toOption == some [(1, 2)]
#guard (prog.a₂.map (·.n)).toOption == some 2
-- at each key the fibre of `dF` is `d` of the fibre; key 0's is empty (`A`'s two targets share no other source)
#guard (do
  let f : List (Int64 × Int64 × Int64) ← prog.dF.map Tab.toList
  let fb (k : Int64) := f.filterMap fun (p : Int64 × Int64 × Int64) => if p.1 == k then some p.2 else none
  let D ← [prog.d₀, prog.d₁, prog.d₂].mapM fun (d : Except String (Tab Obj.long Obj.long)) => d.map Tab.toList
  pure (([0, 1, 2].zip D).all fun (k, R) => (fb k).isPerm R && (k == 0 || !R.isEmpty))).toOption == some true

end Rel.Lang.Test.objVars
