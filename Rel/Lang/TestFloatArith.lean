module

public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

rel_module

/-! The value verbs and the orders at the float atoms (typed base S3): `plus minus times div mod max min` and `< ≤` on
    objects of `f64` and `f32`, each the `Op` composition `stepAt` / `ltAt` states (`fverbBy`, then `Op.fto`), computed
    on the operands' `f64` words. `div` and `mod` are q's: the floor of the quotient, `x - y·(x div y)`. A row whose
    IEEE answer is NaN has no image; an infinity is a value; `-0` is written `+0`. Each old `test` is a definition and
    a `#guard` on its rows worked by hand, compared as a set; a verb at an atom it does not run on is left out by
    `#rel_compile`, its error pinned. Adding an `i64` to an `f64` is a Lean type error here, pinned below. -/

namespace Rel.Lang.TestFloatArith
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
abbrev F : Obj := .atom .f64
abbrev G : Obj := .atom .f32
abbrev L : Obj := .atom .i64
abbrev B : Obj := .atom .u8
abbrev C : Obj := .atom .i8
abbrev H : Obj := .atom .i16
abbrev I : Obj := .atom .i32
abbrev D : Obj := .atom .date
abbrev T : Obj := .atom .datetime

-- by hand: `(-2.0)·0.0 = -0` is written `0`; `0/0` is NaN, so row 1 of `div` and of `mod` has no image; `1/0 = ∞`
-- is a value, so rows 3, 4 of `div` are kept, and `mod` there is `1 - 0·∞` = NaN, none; `7.5 div 2 = 3`,
-- `7.5 mod 2 = 1.5`; `1e308·10` overflows to `∞`, a value; at `f32` `0.1 + 0.2` rounds to the `f32` nearest `0.3`,
-- and `3e38·10` overflows the `f32` range to `∞`
def aF : N ⟶ F := {(0, 1.5), (1, 0.0), (2, 7.5), (3, 1.0), (4, -2.0)}
def bF : N ⟶ F := {(0, 2.0), (1, 0.0), (2, 2.0), (3, 0.0), (4, 0.0)}
def pF : N ⟶ F := {(0, 0.1)}
def qF : N ⟶ F := {(0, 0.2)}
def bigF : N ⟶ F := {(0, 1e308)}
def tenF : N ⟶ F := {(0, 10.0)}
def plF : N ⟶ F := ⟨aF, bF⟩ ≫ plus
def miF : N ⟶ F := ⟨aF, bF⟩ ≫ minus
def tiF : N ⟶ F := ⟨aF, bF⟩ ≫ Row.times
def dvF : N ⟶ F := ⟨aF, aF⟩ ≫ Row.div
def ddF : N ⟶ N := dom (⟨aF, bF⟩ ≫ Row.div)
def mdF : N ⟶ F := ⟨aF, bF⟩ ≫ Row.mod
def mxF : N ⟶ F := ⟨aF, bF⟩ ≫ Row.max
def mnF : N ⟶ F := ⟨aF, bF⟩ ≫ Row.min
def pqF : N ⟶ F := ⟨pF, qF⟩ ≫ plus
def btF : N ⟶ N := dom (⟨bigF, tenF⟩ ≫ Row.times)
def aG : N ⟶ G := {(0, 1.5), (1, 0.0), (2, 7.5), (3, 1.0), (4, -2.0)}
def bG : N ⟶ G := {(0, 2.0), (1, 0.0), (2, 2.0), (3, 0.0), (4, 0.0)}
def pG : N ⟶ G := {(0, 0.1)}
def qG : N ⟶ G := {(0, 0.2)}
def bigG : N ⟶ G := {(0, 3e38)}
def tenG : N ⟶ G := {(0, 10.0)}
def plG : N ⟶ G := ⟨aG, bG⟩ ≫ plus
def miG : N ⟶ G := ⟨aG, bG⟩ ≫ minus
def tiG : N ⟶ G := ⟨aG, bG⟩ ≫ Row.times
def dvG : N ⟶ G := ⟨aG, aG⟩ ≫ Row.div
def ddG : N ⟶ N := dom (⟨aG, bG⟩ ≫ Row.div)
def mdG : N ⟶ G := ⟨aG, bG⟩ ≫ Row.mod
def mxG : N ⟶ G := ⟨aG, bG⟩ ≫ Row.max
def mnG : N ⟶ G := ⟨aG, bG⟩ ≫ Row.min
def pqG : N ⟶ G := ⟨pG, qG⟩ ≫ plus
def btG : N ⟶ N := dom (⟨bigG, tenG⟩ ≫ Row.times)

def x : N ⟶ F := {(0, 1.5), (1, -2.0), (2, 0.0)}
def y : N ⟶ F := {(0, 1.5), (1, 0.0)}
def g : N ⟶ G := {(0, 1.5), (1, -2.0), (2, 0.0)}
def h : N ⟶ G := {(0, 1.5), (1, 0.0)}
def xlt : N ⟶ N := x ≫ «<» 𝟙 ≫ y°
def xle : N ⟶ N := x ≫ leq 𝟙 ≫ y°
def glt : N ⟶ N := g ≫ «<» 𝟙 ≫ h°
def gle : N ⟶ N := g ≫ leq 𝟙 ≫ h°

-- `< ≤ max min` at every ordered atom with no value step (`ordNum`): the integer order of the stored values,
-- `date` as its days, `datetime` as its nanoseconds; `max`/`min` pick an operand by `≤`
-- by hand: `u8` 200 > 3 (unsigned); `i8` -5 < 3; `date` -1 (1969-12-31) < 19000; equal operands give themselves
def ob : N ⟶ B := {(0, 200), (1, 3)}
def ob2 : N ⟶ B := {(0, 100), (1, 250)}
def oc : N ⟶ C := {(0, -5), (1, 3)}
def oc2 : N ⟶ C := {(0, 3), (1, -7)}
def oh : N ⟶ H := {(0, -300), (1, 300)}
def oi : N ⟶ I := {(0, -70000), (1, 70000)}
def od : N ⟶ D := {(0, 19000), (1, -1)}
def od2 : N ⟶ D := {(0, 18000), (1, 0)}
def ot : N ⟶ T := {(0, 5), (1, -5)}
def bLt : N ⟶ N := ob ≫ «<» 𝟙 ≫ ob°
def bLe : N ⟶ N := ob ≫ leq 𝟙 ≫ ob°
def cLt : N ⟶ N := oc ≫ «<» 𝟙 ≫ oc°
def hLt : N ⟶ N := oh ≫ «<» 𝟙 ≫ oh°
def iLt : N ⟶ N := oi ≫ «<» 𝟙 ≫ oi°
def dLt : N ⟶ N := od ≫ «<» 𝟙 ≫ od°
def dLtDom : N ⟶ N := dom (od ≫ «<» 𝟙 ≫ od°)
def tLt : N ⟶ N := ot ≫ «<» 𝟙 ≫ ot°
def tLe : N ⟶ N := ot ≫ leq 𝟙 ≫ ot°
def bMax : N ⟶ B := ⟨ob, ob2⟩ ≫ Row.max
def bMin : N ⟶ B := ⟨ob, ob2⟩ ≫ Row.min
def cMax : N ⟶ C := ⟨oc, oc2⟩ ≫ Row.max
def cMin : N ⟶ C := ⟨oc, oc2⟩ ≫ Row.min
def dMax : N ⟶ D := ⟨od, od2⟩ ≫ Row.max
def dMin : N ⟶ D := ⟨od, od2⟩ ≫ Row.min
def tMax : N ⟶ T := ⟨ot, ot⟩ ≫ Row.max

-- an atom with no value step (`valueAtom`), `succ` at a float, `%` and `sqrt` at an integer: left out
def na : N ⟶ I := {(0, 1)}
def narrow : N ⟶ I := ⟨na, na⟩ ≫ plus
def sa : N ⟶ F := {(0, 1.5)}
def succF : N ⟶ F := sa ≫ succ 𝟙
def ia : N ⟶ N := {(0, 1)}
def divideInt : N ⟶ N := ⟨ia, ia⟩ ≫ Row.divide
def sqrtInt : N ⟶ N := ia ≫ Row.sqrt

-- `%` (q's `divide`): the quotient itself, `fdiv` then `fto`
-- by hand: `1/3` is the `f64` nearest a third; `-7.5/2.5 = -3` exact; `1/0 = ∞` is a value (the one `1e308·10`
-- overflows to), `-1/0 = -∞` another, `0/0` NaN, no row; at `f32` `1/3` is the `f32` nearest a third (`0x3eaaaaab`)
def da : N ⟶ F := {(0, 1.0), (1, 1.0), (2, -7.5)}
def db : N ⟶ F := {(0, 2.0), (1, 3.0), (2, 2.5)}
def one : N ⟶ F := {(0, 1.0)}
def m1 : N ⟶ F := {(0, -1.0)}
def z : N ⟶ F := {(0, 0.0)}
def dg : N ⟶ G := {(0, 1.0), (1, 1.0)}
def dh : N ⟶ G := {(0, 2.0), (1, 3.0)}
def g0 : N ⟶ G := {(0, 0.0)}
def dab : N ⟶ F := ⟨da, db⟩ ≫ Row.divide
def oneZ : N ⟶ F := ⟨one, z⟩ ≫ Row.divide
def mZdom : N ⟶ N := dom (⟨m1, z⟩ ≫ Row.divide)
def mZoneZ : N ⟶ F := (⟨m1, z⟩ ≫ Row.divide) ⊓ (⟨one, z⟩ ≫ Row.divide)
def bigTen : N ⟶ F := ⟨bigF, tenF⟩ ≫ Row.times
def zz : N ⟶ F := ⟨z, z⟩ ≫ Row.divide
def gh : N ⟶ G := ⟨dg, dh⟩ ≫ Row.divide
def g00 : N ⟶ G := ⟨g0, g0⟩ ≫ Row.divide

-- the unary float verbs (`floatOps`): each a row `F ⟶ D`, its `Op` on the `f64` word, then `Op.ofF64` at `D`'s atom
-- (`f64`; `i64` for `floor`); no row where that has no word (NaN, or no `i64` value)
-- by hand: `√4 = 2`, `√0 = 0` exact; `√2` correctly rounded is `0x3ff6a09e667f3bcd`, at `f64` from the `f32` `2.0` too;
-- `√-1` is NaN, no row 2; `-0` is written `0`; `exp 0 = 1`, `log 1 = 0`, `log 0 = -∞` a value, `log -1` NaN no row;
-- `floor -2.5 = -3`
def ua : N ⟶ F := {(0, 4.0), (1, 2.0), (2, -1.0), (3, 0.0)}
def ug : N ⟶ G := {(0, 4.0), (1, 2.0)}
def ux : N ⟶ F := {(0, 2.5), (1, -2.5), (2, 1.5)}
def uSqrt : N ⟶ F := ua ≫ Row.sqrt
def gs : N ⟶ F := ug ≫ Row.sqrt
def xNeg : N ⟶ F := ux ≫ Row.neg
def zNeg : N ⟶ F := z ≫ Row.neg
def xAbs : N ⟶ F := ux ≫ Row.abs
def zExp : N ⟶ F := z ≫ Row.exp
def oneLog : N ⟶ F := one ≫ Row.log
def al : N ⟶ F := (ua ≫ Row.log) ⊓ (z ≫ Row.log)
def zSin : N ⟶ F := z ≫ Row.sin
def zCos : N ⟶ F := z ≫ Row.cos
def zTan : N ⟶ F := z ≫ Row.tan
def zAsin : N ⟶ F := z ≫ Row.asin
def oneAcos : N ⟶ F := one ≫ Row.acos
def zAtan : N ⟶ F := z ≫ Row.atan
def xf : N ⟶ L := ux ≫ Row.floor

-- `round` (no q verb): the `floatOps` row `fround`, half to even (IEEE roundTiesToEven, C `rint`), answered at `i64`
-- as `floor` is; no row where the rounded value has no `i64` word (NaN, `1e300`)
-- by hand: ties `0.5 1.5 2.5 -0.5 -1.5` to the even `0 2 2 -0 -2` (`-0` is the `i64` `0`), `2.4 2.6` to `2 3`;
-- `1e300` has no `i64` word, no row 7; the `f32` `2.5 -3.5 0.75` widened, then `2 -4 1`
def rx : N ⟶ F := {(0, 0.5), (1, 1.5), (2, 2.5), (3, -0.5), (4, -1.5), (5, 2.4), (6, 2.6), (7, 1e300)}
def rg : N ⟶ G := {(0, 2.5), (1, -3.5), (2, 0.75)}
def xr : N ⟶ L := rx ≫ Row.round
def gr : N ⟶ L := rg ≫ Row.round

-- `xexp` (q's `x xexp y`, `x^y`): the `floatOps` row whose `Op` `fpow` reads two operands, a row `F×F ⟶ D`; libm
-- `pow` on the `f64` words, answered at `f64`; no row where that is NaN
-- by hand: `2^10 = 1024`, `(-2)^3 = -8`, `(-8)^0.5` NaN no row 2, `0^0 = 1` as libm's `pow`; `2^3`, `(-2)^2` with the
-- `i64` exponents cast by `$`; the `f32` operands widened, the answer at `f64`
def two : N ⟶ F := {(0, 2.0), (1, -2.0), (2, -8.0), (3, 0.0)}
def ey : N ⟶ F := {(0, 10.0), (1, 3.0), (2, 0.5), (3, 0.0)}
def k : N ⟶ L := {(0, 3), (1, 2)}
def eg : N ⟶ G := {(0, 2.0), (1, 4.0)}
def eh : N ⟶ G := {(0, 3.0), (1, 0.5)}
def tyx : N ⟶ F := ⟨two, ey⟩ ≫ Row.xexp
def kf : N ⟶ F := k ≫ Row.«$»
def tkx : N ⟶ F := ⟨two, kf⟩ ≫ Row.xexp
def ghx : N ⟶ F := ⟨eg, eh⟩ ≫ Row.xexp

/--
error: #rel_compile: `Rel.Lang.TestFloatArith.narrow`: plus on I: I is an object of i32, and plus runs on objects of i64, f32, f64 only; cast first, `x $ F` with `F` an object of i64, f32, f64
---
error: #rel_compile: `Rel.Lang.TestFloatArith.succF`: succ on F: F is an object of f64, and succ runs on objects of i64 only
---
error: #rel_compile: `Rel.Lang.TestFloatArith.divideInt`: divide on Rel.Prelude.prelude.long: Rel.Prelude.prelude.long is an object of i64, and divide runs on objects of f32, f64 only; cast first, `x $ F` with `F` an object of f32, f64
---
error: #rel_compile: `Rel.Lang.TestFloatArith.sqrtInt`: sqrt on Rel.Prelude.prelude.long: Rel.Prelude.prelude.long is an object of i64, and sqrt runs on objects of f32, f64 only; cast first, `x $ F` with `F` an object of f32, f64
---
warning: #rel_compile: no `Rel.Lang.TestFloatArith.bMax.den`: simp leaves the run term's side with [Rel.Obj.prod, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false, flip, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.TestFloatArith.bMin.den`: simp leaves the run term's side with [Rel.Obj.prod, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false, flip, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.TestFloatArith.cMax.den`: simp leaves the run term's side with [Rel.Obj.prod, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false, flip, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.TestFloatArith.cMin.den`: simp leaves the run term's side with [Rel.Obj.prod, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false, flip, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.TestFloatArith.dMax.den`: simp leaves the run term's side with [Rel.Obj.prod, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false, flip, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.TestFloatArith.dMin.den`: simp leaves the run term's side with [Rel.Obj.prod, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false, flip, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.TestFloatArith.tMax.den`: simp leaves the run term's side with [Rel.Obj.prod, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.ordRelDen, Bool.false, flip, Bool.true]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.plF.map (·.toList.isPerm [(0, 3.5), (1, 0), (2, 9.5), (3, 1), (4, -2)])).toOption == some true
#guard (prog.miF.map (·.toList.isPerm [(0, -0.5), (1, 0), (2, 5.5), (3, 1), (4, -2)])).toOption == some true
#guard (prog.tiF.map (·.toList.isPerm [(0, 3), (1, 0), (2, 15), (3, 0), (4, 0)])).toOption == some true
#guard (prog.dvF.map (·.toList.isPerm [(0, 1), (2, 1), (3, 1), (4, 1)])).toOption == some true
#guard (prog.ddF.map (·.toList.isPerm [(0, 0), (2, 2), (3, 3), (4, 4)])).toOption == some true
#guard (prog.mdF.map (·.toList.isPerm [(0, 1.5), (2, 1.5)])).toOption == some true
#guard (prog.mxF.map (·.toList.isPerm [(0, 2), (1, 0), (2, 7.5), (3, 1), (4, 0)])).toOption == some true
#guard (prog.mnF.map (·.toList.isPerm [(0, 1.5), (1, 0), (2, 2), (3, 0), (4, -2)])).toOption == some true
#guard (prog.pqF.map (·.toList.isPerm [(0, 0.30000000000000004)])).toOption == some true
#guard (prog.btF.map (·.toList.isPerm [(0, 0)])).toOption == some true
#guard (prog.plG.map (·.toList.isPerm [(0, 3.5), (1, 0), (2, 9.5), (3, 1), (4, -2)])).toOption == some true
#guard (prog.miG.map (·.toList.isPerm [(0, -0.5), (1, 0), (2, 5.5), (3, 1), (4, -2)])).toOption == some true
#guard (prog.tiG.map (·.toList.isPerm [(0, 3), (1, 0), (2, 15), (3, 0), (4, 0)])).toOption == some true
#guard (prog.dvG.map (·.toList.isPerm [(0, 1), (2, 1), (3, 1), (4, 1)])).toOption == some true
#guard (prog.ddG.map (·.toList.isPerm [(0, 0), (2, 2), (3, 3), (4, 4)])).toOption == some true
#guard (prog.mdG.map (·.toList.isPerm [(0, 1.5), (2, 1.5)])).toOption == some true
#guard (prog.mxG.map (·.toList.isPerm [(0, 2), (1, 0), (2, 7.5), (3, 1), (4, 0)])).toOption == some true
#guard (prog.mnG.map (·.toList.isPerm [(0, 1.5), (1, 0), (2, 2), (3, 0), (4, -2)])).toOption == some true
#guard (prog.pqG.map (·.toList.isPerm [(0, 0.3)])).toOption == some true
#guard (prog.btG.map (·.toList.isPerm [(0, 0)])).toOption == some true
#guard (prog.xlt.map (·.toList.isPerm [(1, 0), (1, 1), (2, 0)])).toOption == some true
#guard (prog.xle.map (·.toList.isPerm [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)])).toOption == some true
#guard (prog.glt.map (·.toList.isPerm [(1, 0), (1, 1), (2, 0)])).toOption == some true
#guard (prog.gle.map (·.toList.isPerm [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)])).toOption == some true
#guard (prog.bLt.map (·.toList.isPerm [(1, 0)])).toOption == some true
#guard (prog.bLe.map (·.toList.isPerm [(0, 0), (1, 0), (1, 1)])).toOption == some true
#guard (prog.cLt.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.hLt.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.iLt.map (·.toList.isPerm [(0, 1)])).toOption == some true
#guard (prog.dLt.map (·.toList.isPerm [(1, 0)])).toOption == some true
#guard (prog.dLtDom.map (·.toList.isPerm [(1, 1)])).toOption == some true
#guard (prog.tLt.map (·.toList.isPerm [(1, 0)])).toOption == some true
#guard (prog.tLe.map (·.toList.isPerm [(0, 0), (1, 0), (1, 1)])).toOption == some true
#guard (prog.bMax.map (·.toList.isPerm [(0, 200), (1, 250)])).toOption == some true
#guard (prog.bMin.map (·.toList.isPerm [(0, 100), (1, 3)])).toOption == some true
#guard (prog.cMax.map (·.toList.isPerm [(0, 3), (1, 3)])).toOption == some true
#guard (prog.cMin.map (·.toList.isPerm [(0, -5), (1, -7)])).toOption == some true
#guard (prog.dMax.map (·.toList.isPerm [(0, 19000), (1, 0)])).toOption == some true
#guard (prog.dMin.map (·.toList.isPerm [(0, 18000), (1, -1)])).toOption == some true
#guard (prog.tMax.map (·.toList.isPerm [(0, 5), (1, -5)])).toOption == some true
#guard (prog.dab.map (·.toList.isPerm [(0, 0.5), (1, 0.3333333333333333), (2, -3.0)])).toOption == some true
#guard (do pure ((← prog.oneZ.map Tab.toList).isPerm (← prog.bigTen.map Tab.toList))).toOption == some true
#guard (prog.mZdom.map (·.toList.isPerm [(0, 0)])).toOption == some true
#guard (prog.mZoneZ.map (·.toList.isPerm [])).toOption == some true
#guard (prog.zz.map (·.toList.isPerm [])).toOption == some true
#guard (prog.gh.map (·.toList.isPerm [(0, 0.5), (1, 0.33333334)])).toOption == some true
#guard (prog.g00.map (·.toList.isPerm [])).toOption == some true
#guard (prog.uSqrt.map (·.toList.isPerm [(0, 2.0), (1, 1.4142135623730951), (3, 0.0)])).toOption == some true
#guard (prog.gs.map (·.toList.isPerm [(0, 2.0), (1, 1.4142135623730951)])).toOption == some true
#guard (prog.xNeg.map (·.toList.isPerm [(0, -2.5), (1, 2.5), (2, -1.5)])).toOption == some true
#guard (do pure ((← prog.zNeg.map Tab.toList).isPerm (← prog.z.map Tab.toList))).toOption == some true
#guard (prog.xAbs.map (·.toList.isPerm [(0, 2.5), (1, 2.5), (2, 1.5)])).toOption == some true
#guard (do pure ((← prog.zExp.map Tab.toList).isPerm (← prog.one.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.oneLog.map Tab.toList).isPerm (← prog.z.map Tab.toList))).toOption == some true
#guard (prog.al.map (·.toList.isPerm [])).toOption == some true
#guard (do pure ((← prog.zSin.map Tab.toList).isPerm (← prog.z.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.zCos.map Tab.toList).isPerm (← prog.one.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.zTan.map Tab.toList).isPerm (← prog.z.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.zAsin.map Tab.toList).isPerm (← prog.z.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.oneAcos.map Tab.toList).isPerm (← prog.z.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.zAtan.map Tab.toList).isPerm (← prog.z.map Tab.toList))).toOption == some true
#guard (prog.xf.map (·.toList.isPerm [(0, 2), (1, -3), (2, 1)])).toOption == some true
#guard (prog.xr.map (·.toList.isPerm [(0, 0), (1, 2), (2, 2), (3, 0), (4, -2), (5, 2), (6, 3)])).toOption == some true
#guard (prog.gr.map (·.toList.isPerm [(0, 2), (1, -4), (2, 1)])).toOption == some true
#guard (prog.tyx.map (·.toList.isPerm [(0, 1024.0), (1, -8.0), (3, 1.0)])).toOption == some true
#guard (prog.tkx.map (·.toList.isPerm [(0, 8.0), (1, 4.0)])).toOption == some true
#guard (prog.ghx.map (·.toList.isPerm [(0, 8.0), (1, 2.0)])).toOption == some true

-- `floor`'s last step `cast f64 i64` (`Op.ofF64 .i64`): `-3.0` to `-3`; `2^63` (out of range), NaN, `±∞` to `2^63`,
-- the word `nanFlag` drops
#guard [0xc008000000000000, 0x43e0000000000000, 0x7ff8000000000000, 0x7ff0000000000000, 0xfff0000000000000].map
  (QAtomicType.castWord .f64 .i64) ==
    [0xfffffffffffffffd, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000]

-- a column holds no NaN (it is the float null), so the NaN row is checked on the words: `fround` keeps the NaN and
-- `Op.ofF64 .i64` writes `2^63`, the word the flag drops; `1e300` the same
#guard [0x7ff8000000000000, (1e300 : Float).toBits].map (fun x => (Kernel.Op.fround.eval 0 x >>=
  (Kernel.Op.ofF64 .i64).eval 0).toOption) == [some 0x8000000000000000, some 0x8000000000000000]

-- an `i64` and an `f64` operand of one verb: a Lean type error; the program casts one with `$` first
/--
error: Application type mismatch: The argument
  plus
has type
  ?m.7 × ?m.7 ⟶ ?m.7
but is expected to have type
  (Obj.long × Obj.atom QAtomicType.f64).El → (Obj.atom QAtomicType.f64).El → Prop
in the application
  ⟨a, b⟩ ≫ plus
-/
#guard_msgs in
example (a : Obj.long ⟶ Obj.long) (b : Obj.long ⟶ .atom .f64) : Obj.long ⟶ .atom .f64 := ⟨a, b⟩ ≫ plus

end Rel.Lang.TestFloatArith
