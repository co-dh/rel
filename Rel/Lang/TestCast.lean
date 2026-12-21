module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

rel_module

/-! The row `$` (typed base S6): `x ≫ $` gives each value of `x` the same number at the target's atom
    (`QAtomicType.embed`), no row where the target holds no such word. A date is its `i32` count of days since
    1970-01-01, a datetime its `i64` count of nanoseconds: `$` reads and writes that count. Each old `test` is a
    definition and a `#guard` on its rows worked by hand. -/

namespace Rel.Lang.TestCast
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
abbrev F : Obj := .atom .f64
abbrev I : Obj := .atom .i32
abbrev D : Obj := .atom .date
abbrev T : Obj := .atom .datetime
abbrev G : Obj := .atom .f32
def a : N ⟶ N := {(0, 0), (1, -7), (2, 3), (3, 9007199254740992), (4, 9007199254740993)}
def i : N ⟶ I := {(0, -5), (1, 0), (2, 7)}
-- by hand: `2^53 + 1` is no `f64` value (53 bits of mantissa), so row 4 has no image; `-7`, `0` are exact
def af : N ⟶ F := a ≫ Row.«$»
def iN : N ⟶ N := i ≫ Row.«$»
def afm : N ⟶ F := (a ≫ Row.«$») ⊓ (a ≫ Row.«$»)
def d : N ⟶ D := {(0, 19000), (1, -5), (2, 16777217)}
def di : N ⟶ I := {(0, 19000), (1, -5)}
def m : N ⟶ N := {(0, 86400000000000), (1, -1)}
def t : N ⟶ T := {(0, 86400000000000), (1, -1)}
def dN : N ⟶ N := d ≫ Row.«$»
def dI : N ⟶ I := d ≫ Row.«$»
def iD : N ⟶ D := di ≫ Row.«$»
def tN : N ⟶ N := t ≫ Row.«$»
def mT : N ⟶ T := m ≫ Row.«$»
def iDI : N ⟶ I := iD ≫ Row.«$»
-- by hand: `2^24 + 1` is no `f32` value (24 bits of mantissa), so day 16777217 has no image
def dG : N ⟶ G := d ≫ Row.«$»
-- a cast that does not keep every value (`QAtomicType.castOK`) is left out by `#rel_compile`, its error naming it
def fx : F ⟶ F := {(1.5, 2.5)}
def floatToInt : F ⟶ N := fx ≫ Row.«$»
def x : N ⟶ N := {(1, 2)}
def narrow : N ⟶ I := x ≫ Row.«$»
def date : N ⟶ D := x ≫ Row.«$»
def prod : N ⟶ N × N := x ≫ Row.«$»
-- a date and a datetime count in different units, so neither casts to the other
def dx : N ⟶ D := {(1, 2)}
def dateTime : N ⟶ T := dx ≫ Row.«$»

/--
error: #rel_compile: `Rel.Lang.TestCast.floatToInt`: $ from F (f64) to long (i64): not every f64 value is a i64 value, and $ keeps a number's value
---
error: #rel_compile: `Rel.Lang.TestCast.narrow`: $ from long (i64) to I (i32): not every i64 value is a i32 value, and $ keeps a number's value
---
error: #rel_compile: `Rel.Lang.TestCast.date`: $ from long (i64) to D (date): not every i64 value is a date value, and $ keeps a number's value
---
error: #rel_compile: `Rel.Lang.TestCast.prod`: $ from long (i64) to long×long (no atom): not every i64 value is a no atom value, and $ keeps a number's value
---
error: #rel_compile: `Rel.Lang.TestCast.dateTime`: $ from D (date) to T (datetime): not every date value is a datetime value, and $ keeps a number's value
-/
#guard_msgs in
#rel_compile prog

#guard (prog.af.map Tab.toList).toOption == some [(0, 0.0), (1, -7.0), (2, 3.0), (3, 9007199254740992.0)]
#guard (prog.iN.map Tab.toList).toOption == some [(0, -5), (1, 0), (2, 7)]
#guard (prog.afm.map Tab.toList).toOption == (prog.af.map Tab.toList).toOption
#guard (prog.dN.map Tab.toList).toOption == some [(0, 19000), (1, -5), (2, 16777217)]
#guard (prog.dI.map Tab.toList).toOption == some [(0, 19000), (1, -5), (2, 16777217)]
#guard (prog.iD.map Tab.toList).toOption == some [(0, 19000), (1, -5)]
#guard (prog.tN.map Tab.toList).toOption == some [(0, 86400000000000), (1, -1)]
#guard (prog.mT.map Tab.toList).toOption == (prog.t.map Tab.toList).toOption
#guard (prog.iDI.map Tab.toList).toOption == (prog.di.map Tab.toList).toOption
#guard (prog.dG.map Tab.toList).toOption == some [(0, 19000.0), (1, -5.0)]

end Rel.Lang.TestCast
