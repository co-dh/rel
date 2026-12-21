module public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Programs.MonoStack public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.MonoStack @[expose] public section

/-! A program calls another `rel_module`'s definitions at its own objects: `MonoStack.I` is `Obj.long`, and so is
this program's `I`, which has a universe besides (`I.U`). -/

rel_module

namespace Rel.Lang.Test.MonoStackCall
open Rel Rel.Prog Rel.Prelude Rel.Programs.MonoStack

/-- an index with a universe -/
abbrev I : Obj := Obj.long
def I.U : I ⟶ I := range 0 5

def st : I × (I.P × (I × I).P) ⟶ I.P × (I × I).P := push (· < ·)
def nx (s : I ⟶ I) : I ⟶ I := nxt (· < ·) s

-- `2 2 1 3` with a repeated element: q's `nextBy` gives `3 3 3 0N` for `<`, `2 3 3 0N` for `≤`, `1 1 0N 0N` for `>`
def t0 : I ⟶ I := {(0, 2), (1, 2), (2, 1), (3, 3)}
def specLt : I ⟶ I := t0° ≫ firstAbove (· < ·) t0 ≫ t0
def progLt : I ⟶ I := nxt (· < ·) t0
def specLe : I ⟶ I := t0° ≫ firstAbove (· ≤ ·) t0 ≫ t0
def progLe : I ⟶ I := nxt (· ≤ ·) t0
def specGt : I ⟶ I := t0° ≫ firstAbove (· > ·) t0 ≫ t0
def progGt : I ⟶ I := nxt (· > ·) t0
-- `2 2`: the first `2` has no later element above it, and the second `2` at or above it
def t1 : I ⟶ I := {(0, 2), (1, 2)}
def progLt1 : I ⟶ I := nxt (· < ·) t1
def progLe1 : I ⟶ I := nxt (· ≤ ·) t1

/--
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.st.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.st`: no row law's right side is it: fun
    x1 x2 =>
  x1 < x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.nx.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.nx`: no row law's right side is it: fun
    x1 x2 =>
  x1 < x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.specLt.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.specLt`: no row law's right side is it: fun
    x1 x2 =>
  x1 < x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLt.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.progLt`: no row law's right side is it: fun
    x1 x2 =>
  x1 < x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.specLe.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.specLe`: no row law's right side is it: fun
    x1 x2 =>
  x1 < x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLe.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.progLe`: no row law's right side is it: fun
    x1 x2 =>
  x1 ≤ x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.specGt.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.specGt`: no row law's right side is it: fun
    x1 x2 =>
  x1 < x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progGt.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.progGt`: no row law's right side is it: fun
    x2 x1 =>
  x2 < x1
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLt1.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.progLt1`: no row law's right side is it: fun
    x1 x2 =>
  x1 < x2
---
error: #rel_compile: no `Rel.Lang.Test.MonoStackCall.progLe1.den`: #rel_compile reify: `Rel.Lang.Test.MonoStackCall.progLe1`: no row law's right side is it: fun
    x1 x2 =>
  x1 ≤ x2
-/
#guard_msgs in
#rel_compile prog

#guard (prog.specLt.map Tab.toList).toOption == some [(1, 3), (2, 3)]
#guard (prog.progLt.map Tab.toList).toOption == some [(1, 3), (2, 3)]
#guard (prog.specLe.map Tab.toList).toOption == some [(1, 3), (2, 2), (2, 3)]
#guard (prog.progLe.map Tab.toList).toOption == some [(1, 3), (2, 2), (2, 3)]
#guard (prog.specGt.map Tab.toList).toOption == some [(2, 1)]
#guard (prog.progGt.map Tab.toList).toOption == some [(2, 1)]
#guard (prog.progLt1.map Tab.toList).toOption == some []
#guard (prog.progLe1.map Tab.toList).toOption == some [(2, 2)]

end Rel.Lang.Test.MonoStackCall
