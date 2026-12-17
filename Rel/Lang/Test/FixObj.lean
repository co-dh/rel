import Rel.Programs.Prelude.Lean

rel_module

/-! The list views of a declared `μ(…)` (old `TestFixObj.fixFold`) read as the folds of `[N]` they are: `μ(L(N))`,
    `L(A,X) = 1 + A×X`, is `[N]` folded from the head (`⦇e, f⦈ʳ`), `μ(R(N))`, `R(A,X) = 1 + X×A`, from the end
    (`⦇e, f⦈`); their `α` (old `fixAlpha`) is the list's algebra. The `L⁺(N)` view (`fold1`, `toNonEmpty`) stays out:
    `#rel_compile` has no `fold1` row. -/

namespace Rel.Lang.Test.fixFold
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev K : Obj := Obj.long
def zr : Obj.one ⟶ N := {((), 0)}
def x : K ⟶ N.L := {(0, [1, 2, 3])}
-- the head: `π₁` keeps the element over the folded tail
def sR : N.L ⟶ N := ⦇zr, π₁⦈ʳ
-- the seed: `π₁` keeps the accumulator over each element
def sL : N.L ⟶ N := ⦇zr, π₁⦈
def xR : K ⟶ N := x ≫ sR
def xL : K ⟶ N := x ≫ sL

-- the old `fixAlpha`'s `L` and `R` views: `α` is the list's algebra `[nil, cons]` (`[nil, snoc]` from the end), and
-- `α° α = 𝟙` on the lists of `xa`
def xa : K ⟶ N.L := {(0, [1, 2]), (1, []), (2, [2])}
def aL : N.L ⟶ N.L := [(nil : Obj.one ⟶ N.L), cons]° ≫ [(nil : Obj.one ⟶ N.L), cons]
def aR : N.L ⟶ N.L := [(nil : Obj.one ⟶ N.L), snoc]° ≫ [(nil : Obj.one ⟶ N.L), snoc]
def xaL : K ⟶ N.L := xa ≫ aL
def xaR : K ⟶ N.L := xa ≫ aR

#rel_compile prog

#guard (prog.xR.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.xL.map (·.toList.isPerm [(0, 0)])).toOption == some true
#guard (do pure ((← prog.xaL.map Tab.toList).isPerm (← prog.xa.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.xaR.map Tab.toList).isPerm (← prog.xa.map Tab.toList))).toOption == some true

end Rel.Lang.Test.fixFold
