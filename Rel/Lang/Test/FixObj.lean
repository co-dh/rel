module public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Lang.Laws.Tree public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.Laws.Tree @[expose] public section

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

-- the old `fixAlphaNat`: `α` at a non-list `μ(G)`, `G(X) = 1 + X` (the naturals), written as `Laws/Tree` writes a tree:
-- the functor a `PF`, the object its `Obj.fix`, a constructor `inl` then the initial algebra's `α`
abbrev natF : Lang.PF Obj true := .sum .one (.X 0) rfl
abbrev T : Obj := .fix natF
def zero : Obj.one ⟶ T := inl ≫ Core.Rel.graph (Lang.PF.initial natF).alpha
def succ : T ⟶ T := (inr : T ⟶ Obj.one + T) ≫ Core.Rel.graph (Lang.PF.initial natF).alpha
-- the old `TestFixCataText.fixCataNat` (FIXF-10i, 10k): `depth ≜ ⦇[{(∗,0)}, sc]⦈` on `μ(1 + X)`; on the empty table it
-- runs on `Vals.none (.fix F)`, on `three = succ³ zero` it runs `α°` on demand (`Tab.alphaConv`) and the fold as
-- `GenK.cata`
def sc : N ⟶ N := {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)}
def three : K ⟶ T := {(0, ())} ≫ zero ≫ succ ≫ succ ≫ succ
def depth : T ⟶ N := (Lang.PF.initial natF).fold ([{((), 0)}, sc] : Obj.one + N ⟶ N)
def dz : K ⟶ N := ⊥ ≫ depth
def d3 : K ⟶ N := three ≫ depth

-- the old `objRelator`: the Egli–Milner relator on finite sets relates {0,1} to {2} along ≤
-- `P`'s membership is `elems ∋` (`powerMembership`); `∋` alone is the list's, an overload at `P` being ambiguous
-- wherever the source object is still open (Laws/Prog's `Row.est_cor`, the prelude's rows)
def egli (S : N ⟶ N) : N.P ⟶ N.P := (elems ≫ ∋ ≫ S) / (elems ≫ ∋) ⊓ ((elems ≫ ∋ ≫ S°) / (elems ≫ ∋))°
def sx : K ⟶ N.P := {(0, [0, 1])} ≫ setify
def sy : K ⟶ N.P := {(0, [2])} ≫ setify
def sxy : N.P ⟶ N.P := sx° ≫ sy
def sxyE : N.P ⟶ N.P := sx° ≫ sy ⊓ egli (· ≤ ·)

/--
error: #rel_compile: no `Rel.Lang.Test.fixFold.zero.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.zero`: no row law's right side is it: Core.Rel.graph
  natF.initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.succ.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.succ`: no row law's right side is it: Core.Rel.graph
  natF.initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.three.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.three`: a literal at K ⟶ ?_, an object no declaration fixes: its table is built at a closed object only: {(0,
    ())}
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.depth.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.depth`: no row law's right side is it: Core.Rel.graph
  natF.initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.dz.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.dz`: no row law's right side is it: Core.Rel.graph
  natF.initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.d3.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.d3`: a literal at K ⟶ ?_, an object no declaration fixes: its table is built at a closed object only: {(0,
    ())}
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.sx.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.sx`: a literal at K ⟶ ?_, an object no declaration fixes: its table is built at a closed object only: {(0,
    [0, 1])}
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.sy.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.sy`: a literal at K ⟶ ?_, an object no declaration fixes: its table is built at a closed object only: {(0,
    [2])}
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.sxy.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.sxy`: a literal at K ⟶ ?_, an object no declaration fixes: its table is built at a closed object only: {(0,
    [0, 1])}
---
error: #rel_compile: no `Rel.Lang.Test.fixFold.sxyE.den`: #rel_compile reify: `Rel.Lang.Test.fixFold.sxyE`: a literal at K ⟶ ?_, an object no declaration fixes: its table is built at a closed object only: {(0,
    [0, 1])}
-/
#guard_msgs in
#rel_compile prog

#guard (prog.xR.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.xL.map (·.toList.isPerm [(0, 0)])).toOption == some true
#guard (do pure ((← prog.xaL.map Tab.toList).isPerm (← prog.xa.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.xaR.map Tab.toList).isPerm (← prog.xa.map Tab.toList))).toOption == some true

#guard (prog.xs1.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.ns1.map (·.toList.isEmpty)).toOption == some true
#guard (prog.xaN.map (·.toList.isPerm [(0, [1, 2]), (2, [2])])).toOption == some true
#guard (do pure ((← prog.sxyE.map Tab.toList) == (← prog.sxy.map Tab.toList) && (← prog.sxy.map Tab.toList).length == 1)).toOption == some true
#guard (prog.zero.map (·.toList.length)).toOption == some 1
#guard (prog.dz.map (·.toList.isEmpty)).toOption == some true
#guard (prog.d3.map Tab.toList).toOption == some [(0, 3)]
-- `d3` re-read (`Tm.peel` through the calls of the own defs) is `three` then `depth`'s hylo, which `Tm.cataOf?`
-- matches: `Tm.gen` runs it as `GenK.cata`
run_meta do
  match ← Expand.reread `Rel.Lang.Test.fixFold.prog (check := false) with
  | .error e => throwError "re-reading prog: {e}"
  | .ok (ds, _, _, _, _, _, _) => match ds.lookup "d3" with
    | some ⟨_, _, t⟩ => match Tm.peel t with
      | PSigma.mk (Lang.Tm.comp _ y) _ => match Tm.peel y with
        | PSigma.mk (Lang.Tm.hylo k _ b) _ => unless (Tm.cataOf? k _ _ b).isSome do throwError "d3: Tm.cataOf? is none"
        | PSigma.mk y _ => throwError "d3: its right factor is no hylo (Tm constructor {y.ctorIdx})"
      | PSigma.mk t _ => throwError "d3 is no composite (Tm constructor {t.ctorIdx})"
    | none => throwError "d3 is missing"

end Rel.Lang.Test.fixFold

/-! The old `TestFixObj.hypCite` and `hypAbsent`: a step cites the theorem's hypothesis `h` as a law with no
    parameters, on the whole step (read right to left), inside a context by congruence (`=`), inside the monotone
    context `L( )` (`⊑`). -/

namespace Rel.Lang.Test.hypCite
open Rel Rel.Prog Rel.Prelude

variable {A B D : Obj}

theorem hypWhole (R S : A ⟶ B) (h : R = S) : S = R :=
  calc S
    _ = R := by rel_step [] h

theorem hypEq (R S : A ⟶ B) (T : B ⟶ D) (h : R = S) : R ≫ T = S ≫ T :=
  calc R ≫ T
    _ = S ≫ T := by rel_step [] h

theorem hypLe (R S : A ⟶ B) (h : R ≤ S) : L R ≤ L S :=
  calc L R
    _ ≤ L S := by rel_step [] h

end Rel.Lang.Test.hypCite
