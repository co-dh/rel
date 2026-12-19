module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! Number verbs and `$` at an object variable of a generic definition (§e): each use instantiates the variable, and
    `#rel_compile` checks the verb at the use's atom, so a verb at an atom it does not run on (`%` at `i64`) is left
    out, its error pinned. A literal in a generic body is a word of the variable's `El` (`OfNat`, `OfScientific`), as
    the prelude's `length` and `sum` read their `0`. A date is its `i32` count of days since 1970-01-01. Each old
    `test` is a definition and a `#guard` on its rows worked by hand, compared as a set. A literal of a generic body at
    `i64` is refused by Lean's elaborator (no `OfScientific` at `i64`), pinned below. -/

namespace Rel.Lang.TestGenericNum
open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

abbrev N : Obj := Obj.long
abbrev F : Obj := .atom .f64
abbrev G : Obj := .atom .f64
abbrev E : Obj := .atom .f32
abbrev D : Obj := .atom .date
abbrev Z : Obj := Obj.long
abbrev I : Obj := Obj.long
abbrev K : Obj := Obj.long
abbrev P : Obj := Obj.long
def P.U : P ⟶ P := range 0 5

def avg {H : Obj} (a b : Obj.one ⟶ H) : Obj.one ⟶ H := ⟨a, b⟩ ≫ Row.divide
def half {H : Obj} [OfNat H.El 2] (a : Obj.one ⟶ H) : Obj.one ⟶ H := ⟨a, {((), 2)}⟩ ≫ Row.divide
def root {H : Obj} (a : Obj.one ⟶ H) : Obj.one ⟶ H := a ≫ Row.sqrt
def toObj {H Y : Obj} (a : Obj.one ⟶ H) : Obj.one ⟶ Y := a ≫ Row.«$»
def daysBetween {O H A : Obj} (a b : O ⟶ H) : O ⟶ A := ⟨a ≫ Row.«$», b ≫ Row.«$»⟩ ≫ minus
-- the day count at an object the library declares, `Z`
def daysZ {O H : Obj} (a b : O ⟶ H) : O ⟶ Z := ⟨a ≫ Row.«$», b ≫ Row.«$»⟩ ≫ minus

-- by hand: 3/4 = 0.75, 4/2 = 2, √4 = 2; 3 as f64 is 3.0; 2024-01-01 is day 19723, so 2024-01-05 − 2024-01-01 = 4
-- days, 2024-03-01 (19783) − 2024-02-28 (19781) = 2 days (2024 is a leap year)
def x : Obj.one ⟶ F := {((), 3.0)}
def y : Obj.one ⟶ F := {((), 4.0)}
def k : Obj.one ⟶ N := {((), 3)}
def avgXY : Obj.one ⟶ F := avg x y
def halfY : Obj.one ⟶ F := half y
def rootY : Obj.one ⟶ F := root y
def kf : Obj.one ⟶ F := toObj k
def a : N ⟶ D := {(0, 19727), (1, 19783)}
def b : N ⟶ D := {(0, 19723), (1, 19781)}
def dn : N ⟶ N := daysBetween a b
def dz : N ⟶ Z := daysZ a b
-- `%` at the integer object `N`: left out
def avgK : Obj.one ⟶ N := avg k k

-- the count of a list cast to f64
def lenN : K.L ⟶ N := length 𝟙
def lenF : K.L ⟶ F := lenN ≫ Row.«$»
def xk : N ⟶ K.L := {(0, [0, 1, 2]), (1, [0])}
def xkl : N ⟶ F := xk ≫ lenF

-- the positions of `p`'s elements, summed and cast
def wsum {B Y : Obj} (p : B ⟶ B) : B.L ⟶ Y := positions (𝟙 : Obj.long ⟶ Obj.long) p ≫ sum ≫ Row.«$»
def sel : K ⟶ K := {(1, 1), (2, 2)}
def xw : N ⟶ K.L := {(0, [0, 1, 2]), (1, [2, 0, 2])}
def w : N ⟶ F := xw ≫ wsum sel

-- an object variable only the result names: each use's declared type puts an object at it
def avgG {H : Obj} : Z.L ⟶ H := ⟨sum ≫ Row.«$», length (𝟙 : Obj.long ⟶ Obj.long) ≫ Row.«$»⟩ ≫ Row.divide
def xz : N ⟶ Z.L := {(0, [1, 2, 3, 4]), (1, [5])}
def m : N ⟶ F := xz ≫ avgG
def g : N ⟶ G := xz ≫ avgG

-- `sum` at the object variable itself, through a second generic definition likewise
def sumT {O H : Obj} [OfNat H.El 0] (x : O ⟶ H.L) : O ⟶ H := x ≫ sum
def sumN {O Y : Obj} [OfNat Y.El 0] (x : O ⟶ Y.L) : O ⟶ Y := sumT x
def avgS {H : Obj} [OfNat H.El 0] : H.L ⟶ H := ⟨sum, length (𝟙 : Obj.long ⟶ Obj.long) ≫ Row.«$»⟩ ≫ Row.divide
def xs : N ⟶ F.L := {(0, [1.5, 2.5]), (1, [0.25])}
def ys : N ⟶ I.L := {(0, [1, 2, 3]), (1, [5, -7])}
def zs : N ⟶ P.L := {(0, [1, 2]), (1, [4, 3])}
def sTx : N ⟶ F := sumT xs
def sNx : N ⟶ F := sumN xs
def aSx : N ⟶ F := xs ≫ avgS
def sTy : N ⟶ I := sumT ys
def sNy : N ⟶ I := sumN ys
def sNz : N ⟶ P := sumN zs

-- a number literal in a generic body, read at each use's object
def inc {H : Obj} [OfScientific H.El] (a : Obj.one ⟶ H) : Obj.one ⟶ H := ⟨a, {((), 0.5)}⟩ ≫ plus
def xi : Obj.one ⟶ F := {((), 1.5)}
def yi : Obj.one ⟶ E := {((), 2.25)}
def incX : Obj.one ⟶ F := inc xi
def incY : Obj.one ⟶ E := inc yi

-- a literal `0` at the variable, compared with an argument in the order of the universe `U`
def sh {H : Obj} [OfNat H.El 0] (U : H ⟶ H) (p : Obj.one ⟶ H) : Obj.one ⟶ H :=
  Row.dom (⟨({((), 0)} : Obj.one ⟶ H), p⟩ ≫ cor (leq U)) ≫ p
def sq {O H C : Obj} [OfNat H.El 0] (U : H ⟶ H) (p : Obj.one ⟶ H) (c : O ⟶ C) : O ⟶ H :=
  ⟨c ≫ Row.«$», (⊤ : O ⟶ Obj.one) ≫ sh U p⟩ ≫ minus
def s {O H C : Obj} [OfNat H.El 0] (U : H ⟶ H) (p : Obj.one ⟶ H) (c : O ⟶ C) : Obj.one ⟶ H :=
  summarize (L (sq U p c) ≫ sum) (sq U p c)
def sp : Obj.one ⟶ F := {((), 1.5)}
def s0 : Obj.one ⟶ F := {((), 0.0)}
def sc : N ⟶ F := {(0, 1.0), (1, 2.0), (2, 4.0)}
def spc : Obj.one ⟶ F := s 𝟙 sp sc
def s0c : Obj.one ⟶ F := s 𝟙 s0 sc

/--
error: #rel_compile: `Rel.Lang.TestGenericNum.avgK`: `avg` at this call, where H is long: divide on Rel.Prelude.prelude.long: Rel.Prelude.prelude.long is an object of i64, and divide runs on objects of f32, f64 only; cast first, `x $ F` with `F` an object of f32, f64
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.avg.den`: no run term's den Rel.Lang.TestGenericNum.prog.avg.den: no term: a pair test, or a body expanded at each use
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.half.den`: no run term's den Rel.Lang.TestGenericNum.prog.half.den: no term: a pair test, or a body expanded at each use
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.root.den`: no run term's den Rel.Lang.TestGenericNum.prog.root.den: no term: a pair test, or a body expanded at each use
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.lenN.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.lenF.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.xkl.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.wsum.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.w.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.avgG.den`: no run term's den Rel.Lang.TestGenericNum.prog.avgG.den: no term: a pair test, or a body expanded at each use
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.m.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.g.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.avgS.den`: no run term's den Rel.Lang.TestGenericNum.prog.avgS.den: no term: a pair test, or a body expanded at each use
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.sTx.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.sNx.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.aSx.den`: simp leaves the run term's side with [Rel.Lang.sumAt, Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.sTy.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.sNy.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.sNz.den`: simp leaves the run term's side with [Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.inc.den`: no run term's den Rel.Lang.TestGenericNum.prog.inc.den: no term: a pair test, or a body expanded at each use
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.spc.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericNum.s0c.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.avgXY.map Tab.toList).toOption == some [((), 0.75)]
#guard (prog.halfY.map Tab.toList).toOption == some [((), 2.0)]
#guard (prog.rootY.map Tab.toList).toOption == some [((), 2.0)]
#guard (prog.kf.map Tab.toList).toOption == some [((), 3.0)]
#guard (prog.dn.map (·.toList.isPerm [(0, 4), (1, 2)])).toOption == some true
#guard (prog.dz.map (·.toList.isPerm [(0, 4), (1, 2)])).toOption == some true
-- by hand: [0 1 2] has 3 elements, [0] one; the 1 and 2 of [0 1 2] are at 1, 2 (sum 3), of [2 0 2] at 0, 2 (sum 2)
#guard (prog.xkl.map (·.toList.isPerm [(0, 3.0), (1, 1.0)])).toOption == some true
#guard (prog.w.map (·.toList.isPerm [(0, 3.0), (1, 2.0)])).toOption == some true
-- by hand: (1+2+3+4)/4 = 2.5, 5/1 = 5
#guard (prog.m.map (·.toList.isPerm [(0, 2.5), (1, 5.0)])).toOption == some true
#guard (prog.g.map (·.toList.isPerm [(0, 2.5), (1, 5.0)])).toOption == some true
-- by hand: 1.5+2.5 = 4, 4/2 = 2; 1+2+3 = 6, 5−7 = −2; at P = 0…5, 1+2 = 3 and 4+3 = 7 ∉ P, so row 1 has no sum
#guard (prog.sTx.map (·.toList.isPerm [(0, 4.0), (1, 0.25)])).toOption == some true
#guard (prog.sNx.map (·.toList.isPerm [(0, 4.0), (1, 0.25)])).toOption == some true
#guard (prog.aSx.map (·.toList.isPerm [(0, 2.0), (1, 0.25)])).toOption == some true
#guard (prog.sTy.map (·.toList.isPerm [(0, 6), (1, -2)])).toOption == some true
#guard (prog.sNy.map (·.toList.isPerm [(0, 6), (1, -2)])).toOption == some true
#guard (prog.sNz.map Tab.toList).toOption == some [(0, 3)]
-- by hand: 1.5 + 0.5 = 2, 2.25 + 0.5 = 2.75, both exact in f32
#guard (prog.incX.map Tab.toList).toOption == some [((), 2.0)]
#guard (prog.incY.map Tab.toList).toOption == some [((), 2.75)]
-- by hand: 0 ≤ 1.5, so h = 1.5 and q = {−0.5, 0.5, 2.5}, sum 2.5; 0 ≤ 0, so h = 0 and q = c, sum 7
#guard (prog.spc.map Tab.toList).toOption == some [((), 2.5)]
#guard (prog.s0c.map Tab.toList).toOption == some [((), 7.0)]

-- `inc`'s literal `0.5` at `N`, an object of `i64`: refused by Lean's elaborator
/--
error: failed to synthesize instance of type class
  OfScientific N.El

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Obj.one ⟶ N := inc k

end Rel.Lang.TestGenericNum
