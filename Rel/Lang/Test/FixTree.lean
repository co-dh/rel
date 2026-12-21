module 
public import Rel.Lang.Laws.Tree  public meta import Rel.Lang.Laws.Tree public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! The binary-tree rows of the old `TestFixCataText` (FIXF-12e, 12g, R1, R4, R7) on the tip tree `μ(N + X×X)`:
    `Laws/Tree`'s `Obj.tipTree`, `tip = inl α`, `bin = inr α`, `⦇h⦈` the fold of `PF.initial (tipF N)`.
    `tips ≜ ⦇[𝟙, plus]⦈` reads both children of a `bin` (12 on `two = bin(bin(tip 3, tip 4), tip 5)`), `first ≜ ⦇[𝟙, π₁]⦈`
    the leftmost tip, the type functor `T(s) = ⦇(s + 𝟙×𝟙) α⦈` adds 1 at every tip, and `α°` at 2 `X` places per row
    (`Vals.alphaConvK`) gives back the pair of subtrees under `inr`. -/

namespace Rel.Lang.Test.fixTree
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 20
abbrev K : Obj := Obj.long
def s : N ⟶ N := {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12)}
def l2 : K ⟶ N.tipTree := {(0, 2)} ≫ tip
def l3 : K ⟶ N.tipTree := {(0, 3)} ≫ tip
def l4 : K ⟶ N.tipTree := {(0, 4)} ≫ tip
def l5 : K ⟶ N.tipTree := {(0, 5)} ≫ tip
def l6 : K ⟶ N.tipTree := {(0, 6)} ≫ tip
def t23 : K ⟶ N.tipTree := ⟨l2, l3⟩ ≫ bin
def t34 : K ⟶ N.tipTree := ⟨l3, l4⟩ ≫ bin
def t45 : K ⟶ N.tipTree := ⟨l4, l5⟩ ≫ bin
def two : K ⟶ N.tipTree := ⟨t34, l5⟩ ≫ bin
def two1 : K ⟶ N.tipTree := ⟨t45, l6⟩ ≫ bin

-- R4: `tips` on a tip and on `two` runs `GenK.cata`'s level run (2 `X` places)
def tips : N.tipTree ⟶ N := ⦇[𝟙, plus]⦈
def sl : K ⟶ N := l3 ≫ tips
def s2 : K ⟶ N := two ≫ tips
-- R1: the leftmost tip
def first : N.tipTree ⟶ N := ⦇[𝟙, π₁]⦈
def f3 : K ⟶ N := l3 ≫ first
def f2 : K ⟶ N := two ≫ first

-- 12e, 12g, R4: the type functor `T(s)` on the empty table, on `bin(tip 2, tip 3)` and on `two`
def inc : N.tipTree ⟶ N.tipTree := (Lang.PF.initial (tipF N)).fold ((s ⊕ (𝟙 × 𝟙)) ≫ Core.Rel.graph (Lang.PF.initial (tipF N)).alpha)
def dz : K ⟶ N.tipTree := ⊥ ≫ inc
def y : K ⟶ N.tipTree := t23 ≫ inc
def yb : K ⟶ N.tipTree := two ≫ inc

-- R1: `α°` of `two` is the pair of its subtrees under `inr`, `α` takes it back, and a tip comes back under `inl`
def cu : K ⟶ N + (N.tipTree × N.tipTree) := two ≫ (Core.Rel.graph (Lang.PF.initial (tipF N)).alpha)°
def cv : K ⟶ N + (N.tipTree × N.tipTree) := ⟨t34, l5⟩ ≫ inr
def ca : K ⟶ N.tipTree := cu ≫ Core.Rel.graph (Lang.PF.initial (tipF N)).alpha
def leaf : K ⟶ N + (N.tipTree × N.tipTree) := l3 ≫ (Core.Rel.graph (Lang.PF.initial (tipF N)).alpha)°
def leafV : K ⟶ N + (N.tipTree × N.tipTree) := {(0, 3)} ≫ inl

/--
error: #rel_compile: no `Rel.Lang.Test.fixTree.l2.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.l2`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.l3.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.l3`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.l4.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.l4`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.l5.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.l5`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.l6.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.l6`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.t23.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.t23`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.t34.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.t34`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.t45.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.t45`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.two.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.two`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.two1.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.two1`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.tips.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.tips`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.sl.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.sl`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.s2.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.s2`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.first.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.first`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.f3.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.f3`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.f2.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.f2`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.inc.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.inc`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.dz.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.dz`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.y.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.y`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.yb.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.yb`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.cu.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.cu`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.cv.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.cv`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.ca.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.ca`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
---
error: #rel_compile: no `Rel.Lang.Test.fixTree.leaf.den`: #rel_compile reify: `Rel.Lang.Test.fixTree.leaf`: no row law's right side is it: Core.Rel.graph
  (tipF N).initial.alpha
-/
#guard_msgs in
#rel_compile prog

#guard (prog.sl.map Tab.toList).toOption == some [(0, 3)]
#guard (prog.s2.map Tab.toList).toOption == some [(0, 12)]
#guard (prog.f3.map Tab.toList).toOption == some [(0, 3)]
#guard (prog.f2.map Tab.toList).toOption == some [(0, 3)]
#guard (prog.dz.map (·.toList.isEmpty)).toOption == some true
#guard (do pure ((← prog.y.map Tab.toList) == (← prog.t34.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.yb.map Tab.toList) == (← prog.two1.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.cu.map Tab.toList) == (← prog.cv.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.ca.map Tab.toList) == (← prog.two.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.leaf.map Tab.toList) == (← prog.leafV.map Tab.toList))).toOption == some true

-- `cmapOf?` refuses a map that is not `𝟙` at an `X` place
#guard (Tm.cmapOf? .long (.X 0) (.X 0) Tm.zero).isNone

-- R4: the run path, read off the re-read terms `Tm.gen` runs (`Tm.peel` through the calls of the own defs): `⦇h⦈` is
-- the call of `Laws/Tree`'s `foldTip` given `h` (`arg`), its body a hylo that `Tm.cataOf?` matches at 2 `X` places,
-- so `s2` runs `GenK.cata` (`treeMapOf?` needs `h` in the body, so a `⦇h⦈` type functor never runs `GenK.treeMap`)
run_meta do
  match ← Expand.reread `Rel.Lang.Test.fixTree.prog (check := false) with
  | .error e => throwError "re-reading prog: {e}"
  | .ok (ds, _, _, _, _, _, _) => match ds.lookup "s2" with
    | some ⟨_, _, t⟩ => match Tm.peel t with
      | PSigma.mk (Lang.Tm.comp _ y) _ => match Tm.peel y with
        | PSigma.mk (Lang.Tm.arg f _) _ => match Tm.peel f with
          | PSigma.mk (Lang.Tm.call _ `foldTip _ _ b) _ => match Tm.peel b with
            | PSigma.mk (Lang.Tm.hylo k _ b) _ => match Tm.cataOf? k _ _ b with
              | some ⟨F, _, _⟩ => unless F.places = 2 do throwError "s2: {F.places} X places, not 2"
              | none => throwError "s2: Tm.cataOf? is none"
            | PSigma.mk b _ => throwError "s2: foldTip's body is no hylo (Tm constructor {b.ctorIdx})"
          | PSigma.mk f _ => throwError "s2: no call of foldTip (Tm constructor {f.ctorIdx})"
        | PSigma.mk y _ => throwError "s2: its right factor is no `arg` (Tm constructor {y.ctorIdx})"
      | PSigma.mk t _ => throwError "s2 is no composite (Tm constructor {t.ctorIdx})"
    | none => throwError "s2 is missing"

-- 12e: `inc` written as the fold of `PF.initial` is an inline hylo whose body `Tm.treeMapOf?` matches, so `yb` runs
-- `GenK.treeMap`
run_meta do
  match ← Expand.reread `Rel.Lang.Test.fixTree.prog (check := false) with
  | .error e => throwError "re-reading prog: {e}"
  | .ok (ds, _, _, _, _, _, _) => match ds.lookup "yb" with
    | some ⟨_, _, t⟩ => match Tm.peel t with
      | PSigma.mk (Lang.Tm.comp _ y) _ => match Tm.peel y with
        | PSigma.mk (Lang.Tm.hylo k _ b) _ => unless (Tm.treeMapOf? k b).isSome do throwError "yb: Tm.treeMapOf? is none"
        | PSigma.mk y _ => throwError "yb: its right factor is no hylo (Tm constructor {y.ctorIdx})"
      | PSigma.mk t _ => throwError "yb is no composite (Tm constructor {t.ctorIdx})"
    | none => throwError "yb is missing"

end Rel.Lang.Test.fixTree
