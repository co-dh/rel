module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The prelude's list rows `take` `drop` `rtake` `rdrop` (q's `n#x` `n_x` `(-n)#x` `(-n)_x`): `split(n)` and
    `rsplit(n)` with a projection (owner G), so a count past the length has no image, as a count below `0`. The
    count `2` on lists of length `0`, `1`, `2`, `5` (`v`): only the lists of length `2` and `5` have an image. On
    `x = [3 1 2]`, `[1]` each row against the cut it names. -/

namespace Rel.Lang.Test.takeDrop
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 3
def v : K ⟶ N.L := {(0, []), (1, [7]), (2, [3, 1]), (3, [3, 1, 2, 5, 6])}
def vt : K ⟶ N.L := v ≫ take {((), 2)}
def vd : K ⟶ N.L := v ≫ drop {((), 2)}
def vrt : K ⟶ N.L := v ≫ rtake {((), 2)}
def vrd : K ⟶ N.L := v ≫ rdrop {((), 2)}
def ng : K ⟶ N.L := v ≫ take {((), -1)}
def x : K ⟶ N.L := {(0, [3, 1, 2]), (1, [1])}
def t2 : K ⟶ N.L := x ≫ take {((), 2)}
def rt1 : K ⟶ N.L := x ≫ rtake {((), 1)}
def rt2 : K ⟶ N.L := x ≫ rtake {((), 2)}
def d1 : K ⟶ N.L := x ≫ drop {((), 1)}
def rd1 : K ⟶ N.L := x ≫ rdrop {((), 1)}
def rd2 : K ⟶ N.L := x ≫ rdrop {((), 2)}
def t1h : K ⟶ N := x ≫ take {((), 1)} ≫ «at» 0
def h : K ⟶ N := x ≫ cons° ≫ π₁
def rt1h : K ⟶ N := x ≫ rtake {((), 1)} ≫ «at» 0
def l : K ⟶ N := x ≫ snoc° ≫ π₂
def tl : K ⟶ N.L := x ≫ cons° ≫ π₂
def ini : K ⟶ N.L := x ≫ snoc° ≫ π₁
def tdc : K ⟶ N.L := x ≫ ⟨take {((), 2)}, drop {((), 2)}⟩ ≫ cat
def rdc : K ⟶ N.L := x ≫ ⟨rdrop {((), 2)}, rtake {((), 2)}⟩ ≫ cat

#rel_compile prog

#guard (prog.vt.map (·.toList.isPerm [(2, [3, 1]), (3, [3, 1])])).toOption == some true
#guard (prog.vd.map (·.toList.isPerm [(2, []), (3, [2, 5, 6])])).toOption == some true
#guard (prog.vrt.map (·.toList.isPerm [(2, [3, 1]), (3, [5, 6])])).toOption == some true
#guard (prog.vrd.map (·.toList.isPerm [(2, []), (3, [3, 1, 2])])).toOption == some true
#guard (prog.ng.map (·.toList.isPerm [])).toOption == some true
#guard (prog.t2.map (·.toList.isPerm [(0, [3, 1])])).toOption == some true
#guard (prog.rt1.map (·.toList.isPerm [(0, [2]), (1, [1])])).toOption == some true
#guard (prog.rt2.map (·.toList.isPerm [(0, [1, 2])])).toOption == some true
#guard (prog.d1.map (·.toList.isPerm [(0, [1, 2]), (1, [])])).toOption == some true
#guard (prog.rd1.map (·.toList.isPerm [(0, [3, 1]), (1, [])])).toOption == some true
#guard (prog.rd2.map (·.toList.isPerm [(0, [3])])).toOption == some true
-- each row against the cut it names: `take 1 at 0 = cons° π₁`, `rtake 1 at 0 = snoc° π₂`, `drop 1 = cons° π₂`,
-- `rdrop 1 = snoc° π₁`, `take 2 ⧺ drop 2 ⊑ 𝟙`, `rdrop 2 ⧺ rtake 2 ⊑ 𝟙` (only `[3 1 2]` has length 2 or more)
#guard (do let a ← prog.t1h; let b ← prog.h; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.rt1h; let b ← prog.l; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.d1; let b ← prog.tl; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (do let a ← prog.rd1; let b ← prog.ini; pure (a.toList.isPerm b.toList)).toOption == some true
#guard (prog.tdc.map (·.toList.isPerm [(0, [3, 1, 2])])).toOption == some true
#guard (prog.rdc.map (·.toList.isPerm [(0, [3, 1, 2])])).toOption == some true

end Rel.Lang.Test.takeDrop
