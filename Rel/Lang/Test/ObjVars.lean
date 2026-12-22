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
def a₁ : X ⟶ N := X.U ≫ uq R₁ ≫ N.U
def b₁ : X ⟶ N := X.U ≫ uX R₁ ≫ N.U
def a₂ : N ⟶ X := N.U ≫ uq R₂ ≫ X.U
def b₂ : N ⟶ X := N.U ≫ uN R₂ ≫ X.U
def d {A : Obj} (R : A ⟶ A) : A ⟶ A := R ⊓ (R° \ 𝟙)
def F₀ : X ⟶ X := {(0, 1), (0, 2)}
def F₁ : X ⟶ X := {(0, 1), (1, 2)}
def F₂ : X ⟶ X := {(0, 0), (1, 0), (1, 1), (2, 0)}
def Fm : K ⟶ X × X := {(0, (0, 1)), (0, (0, 2)), (1, (0, 1)), (1, (1, 2)), (2, (0, 0)), (2, (1, 0)), (2, (1, 1)), (2, (2, 0))}
-- `d` at `X` within its universe, which its division reads (owner G: written once, here)
def dX (R : X ⟶ X) : X ⟶ X := X.U ≫ d R ≫ X.U
def dF : K ⟶ X × X := K.U ≫ dX⟪Fm⟫
def d₀ : X ⟶ X := dX F₀
def d₁ : X ⟶ X := dX F₁
def d₂ : X ⟶ X := dX F₂
def e₁ : N ⟶ X := N.U ≫ uq (R₂ ≫ X.U) ≫ X.U
def rq {A B : Obj} (R : B ⟶ A) : A ⟶ B := R° ⊓ (𝟙 / R)
def e₂ : N ⟶ X := N.U ≫ rq R₁ ≫ X.U
-- a bare division over object variables: one universe argument per object variable (owner G: written once, here), so the
-- body knows its domain where the call stays a call (`R` is read twice)
def bd {A B : Obj} (UA : A ⟶ A) (UB : B ⟶ B) (R : A ⟶ B) : A ⟶ B := (UA ≫ (R° \ 𝟙) ≫ UB) ⊔ (UA ≫ (R° \ 𝟙) ≫ UB) ≫ R° ≫ R
def bX (R : X ⟶ N) : X ⟶ N := (X.U ≫ (R° \ 𝟙) ≫ N.U) ⊔ (X.U ≫ (R° \ 𝟙) ≫ N.U) ≫ R° ≫ R
def g₁ : X ⟶ N := bd X.U N.U R₁
def g₂ : X ⟶ N := bX R₁

set_option rel_compile.plan true
#rel_compile prog

-- `B` alone reaches `z`; `x` and `z` each have one source in `R₂`
#guard (do pure ((← prog.a₁.map Tab.toList).isPerm (← prog.b₁.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.a₂.map Tab.toList).isPerm (← prog.b₂.map Tab.toList))).toOption == some true
#guard (prog.a₁.map Tab.toList).toOption == some [(1, 2)]
#guard (prog.a₂.map (·.n)).toOption == some 2
#guard (do pure ((← prog.g₁.map Tab.toList).isPerm (← prog.g₂.map Tab.toList))).toOption == some true
-- `0` has two targets, `1` the target `2`, and `2`, with none, is related to all three
#guard (prog.g₁.map (·.toList.isPerm [(1, 2), (2, 0), (2, 1), (2, 2)])).toOption == some true
-- a closed argument expands as a value does; the `𝟙` of `𝟙 / R` is bounded as the one of `R° \ 𝟙`
#guard (do pure ((← prog.e₁.map Tab.toList).isPerm (← prog.a₂.map Tab.toList))).toOption == some true
#guard (prog.e₂.map Tab.toList).toOption == some [(2, 1)]
-- at each key the fibre of `dF` is `d` of the fibre; key 0's is empty (`A`'s two targets share no other source)
#guard (do
  let f : List (Int64 × Int64 × Int64) ← prog.dF.map Tab.toList
  let fb (k : Int64) := f.filterMap fun (p : Int64 × Int64 × Int64) => if p.1 == k then some p.2 else none
  let D ← [prog.d₀, prog.d₁, prog.d₂].mapM fun (d : Except String (Tab Obj.long Obj.long)) => d.map Tab.toList
  pure (([0, 1, 2].zip D).all fun (k, R) => (fb k).isPerm R && (k == 0 || !R.isEmpty))).toOption == some true

end Rel.Lang.Test.objVars
