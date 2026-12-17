import Rel.Programs.Prelude.Lean

rel_module

/-! The list views of a declared `μ(…)` (old `TestFixObj.fixFold`) read as the folds of `[N]` they are: `μ(L(N))`,
    `L(A,X) = 1 + A×X`, is `[N]` folded from the head (`⦇e, f⦈ʳ`), `μ(R(N))`, `R(A,X) = 1 + X×A`, from the end
    (`⦇e, f⦈`); their `α` (old `fixAlpha`) is the list's algebra. The `L⁺(N)` view, `NE(A,X) = A + A×X`, is the
    non-empty lists: its fold is `fold1`, its `α` `[wrap, (𝟙 × nonEmpty) cons]`. -/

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

-- the old `fixFold`'s `L⁺` view: `μ(NE(N))`, `NE(A,X) = A + A×X`, is the non-empty lists of `[N]`; its fold `⦇𝟙, π₁⦈`
-- is `fold1 𝟙 π₁` (the head), which has no image at `nil` (`fold1NonEmpty`)
def s1 : N.L ⟶ N := fold1 𝟙 π₁
def xs1 : K ⟶ N := x ≫ s1
def ns1 : Obj.one ⟶ N := nil ≫ s1
-- the old `fixAlpha`'s `L⁺` view: `α = [wrap, (𝟙 × nonEmpty) cons]` on `A + A×L⁺(A)`, `wrap = Λ 𝟙 ≫ elems` the
-- singleton; `α° α = 𝟙` on the non-empty lists of `xa`
def wrap : N ⟶ N.L := Λ 𝟙 ≫ elems
def aN : N.L ⟶ N.L := [wrap, (𝟙 × nonEmpty) ≫ cons]° ≫ [wrap, (𝟙 × nonEmpty) ≫ cons]
def xaN : K ⟶ N.L := xa ≫ aN

#rel_compile prog

#guard (prog.xR.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.xL.map (·.toList.isPerm [(0, 0)])).toOption == some true
#guard (do pure ((← prog.xaL.map Tab.toList).isPerm (← prog.xa.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.xaR.map Tab.toList).isPerm (← prog.xa.map Tab.toList))).toOption == some true

#guard (prog.xs1.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.ns1.map (·.toList.isEmpty)).toOption == some true
#guard (prog.xaN.map (·.toList.isPerm [(0, [1, 2]), (2, [2])])).toOption == some true

end Rel.Lang.Test.fixFold
