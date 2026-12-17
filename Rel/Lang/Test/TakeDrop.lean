import Rel.Programs.Prelude.Lean

rel_module

/-! The prelude's list rows `take` `drop` `rtake` `rdrop` (q's `n#x` `n_x` `-n#x` `-n_x`) at a count on `Obj.long`. The
    count `2` on lists of length `0`, `1`, `2`, `5` (`v`): each row saturates once the count reaches the length, as
    Mathlib's `List.take` `List.drop` `List.rtake` `List.rdrop`. On `x = [3 1 2]`, `[1]` the rows of the old signed
    `take(n)`/`drop(n)`: `take(−1)` is `rtake 1`, `drop(−1)` is `rdrop 1`; `take 2` of `[1]` is now `[1]` (the old
    signed row had no image past the length). A count below `0` has no image (`ng`). -/

namespace Rel.Lang.Test.takeDrop
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 3
def v : K ⟶ N.L := {(0, []), (1, [7]), (2, [3, 1]), (3, [3, 1, 2, 5, 6])}
def c2 : K ⟶ Obj.long := {(0, 2), (1, 2), (2, 2), (3, 2)}
def vt : K ⟶ N.L := ⟨c2, v⟩ ≫ take
def vd : K ⟶ N.L := ⟨c2, v⟩ ≫ drop
def vrt : K ⟶ N.L := ⟨c2, v⟩ ≫ rtake
def vrd : K ⟶ N.L := ⟨c2, v⟩ ≫ rdrop
def ng : K ⟶ N.L := ⟨({(3, -1)} : K ⟶ Obj.long), v⟩ ≫ take
def x : K ⟶ N.L := {(0, [3, 1, 2]), (1, [1])}
def c1 : K ⟶ Obj.long := {(0, 1), (1, 1)}
def cc2 : K ⟶ Obj.long := {(0, 2), (1, 2)}
def t2 : K ⟶ N.L := ⟨cc2, x⟩ ≫ take
def rt1 : K ⟶ N.L := ⟨c1, x⟩ ≫ rtake
def d1 : K ⟶ N.L := ⟨c1, x⟩ ≫ drop
def rd1 : K ⟶ N.L := ⟨c1, x⟩ ≫ rdrop
def t1h : K ⟶ N := ⟨c1, x⟩ ≫ take ≫ «at» 0
def h : K ⟶ N := x ≫ cons° ≫ π₁
def rt1h : K ⟶ N := ⟨c1, x⟩ ≫ rtake ≫ «at» 0
def l : K ⟶ N := x ≫ snoc° ≫ π₂
def tl : K ⟶ N.L := x ≫ cons° ≫ π₂
def ini : K ⟶ N.L := x ≫ snoc° ≫ π₁
def tdc : K ⟶ N.L := ⟨⟨cc2, x⟩ ≫ take, ⟨cc2, x⟩ ≫ drop⟩ ≫ cat

#rel_compile prog

#guard (prog.vt.map (·.toList.isPerm [(0, []), (1, [7]), (2, [3, 1]), (3, [3, 1])])).toOption == some true
#guard (prog.vd.map (·.toList.isPerm [(0, []), (1, []), (2, []), (3, [2, 5, 6])])).toOption == some true
#guard (prog.vrt.map (·.toList.isPerm [(0, []), (1, [7]), (2, [3, 1]), (3, [5, 6])])).toOption == some true
#guard (prog.vrd.map (·.toList.isPerm [(0, []), (1, []), (2, []), (3, [3, 1, 2])])).toOption == some true
#guard (prog.ng.map (·.toList.isPerm [])).toOption == some true
#guard (prog.t2.map (·.toList.isPerm [(0, [3, 1]), (1, [1])])).toOption == some true
#guard (prog.rt1.map (·.toList.isPerm [(0, [2]), (1, [1])])).toOption == some true
#guard (prog.d1.map (·.toList.isPerm [(0, [1, 2]), (1, [])])).toOption == some true
#guard (prog.rd1.map (·.toList.isPerm [(0, [3, 1]), (1, [])])).toOption == some true
-- each row against the cut it names: `take 1 at 0 = cons° π₁`, `rtake 1 at 0 = snoc° π₂`, `drop 1 = cons° π₂`,
-- `rdrop 1 = snoc° π₁`, `take 2 ⧺ drop 2 = 𝟙`
#guard (do let a ← prog.t1h; let b ← prog.h; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.rt1h; let b ← prog.l; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.d1; let b ← prog.tl; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.rd1; let b ← prog.ini; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.tdc; let b ← prog.x; pure (a.toList.isPerm b.toList)).toOption == some true

end Rel.Lang.Test.takeDrop
