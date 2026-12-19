module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

/-! The kernel path's row `F` (`Tab.map`): `kernMap` runs it.
    `x` holds an empty cell (2), a singleton (7), equal elements (4, 6) and an element `r` relates to nothing (9, in 8);
    `z` is empty (an empty demand). `f1` maps by a function (`succ`, one pass); `f2` by `r`, which gives `1` two images
    and `9` none (the fold); `sz` is a hylo over the list functor (`kids`'s target `[E]`), the size of each subtree,
    written as the least fixed point it is. Each old `test e = literal` is the literal as a definition `eE`, compared by
    value as a set. -/

rel_module

namespace Rel.Lang.Test.kernMap
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 10
abbrev E : Obj := Obj.long
def E.U : E ⟶ E := range 0 6
def x : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [2, 2]), (5, [4, 4]), (6, [5, 1, 1, 3]), (7, [3]), (8, [2, 9])}
def z : N ⟶ N := x ≫ (⊥ : N.L ⟶ N)
def r : N ⟶ N := {(1, 1), (1, 7), (2, 2), (3, 3), (4, 4), (5, 5)}
def f1 : N ⟶ N.L := x ≫ L (succ N.U)
def f2 : N ⟶ N.L := x ≫ L r
def f3 : N ⟶ N.L := z ≫ x ≫ L (succ N.U)
def boss : E ⟶ E := {(1, 0), (2, 0), (3, 1), (4, 3), (5, 3)}
def kids : E ⟶ E.L := Λ boss° ≫ elems
def S : E × N.L ⟶ N := π₂ ≫ sum ≫ succ N.U
/-- `hylo(⟨𝟙, kids⟩, S)`: the least `X = ⟨𝟙, kids⟩ (𝟙 × L(X)) S` -/
def sz : E ⟶ N := Core.Rel.mu fun X => ⟨𝟙, kids⟩ ≫ (𝟙 × L X) ≫ S
/-- the old `test ⟨𝟙,{(0,1 2),(1,[]),(2,3 3)}⟩ S`: the sum of the array, plus one -/
def sS : E ⟶ N := ⟨𝟙, ({(0, [1, 2]), (1, []), (2, [3, 3])} : E ⟶ N.L)⟩ ≫ S
-- the rows worked by hand from each definition's relations, not read from a run: `F(succ)` each element plus one, the
-- shape kept; `F(r)` each element by `r`, one row per choice (`1` has two images, `9` none, so `8` has no row);
-- `Λ(boss°)` each element of `E` with the set of the elements whose boss it is, empty included; `sz(e) = 1 + Σ sz(kids(e))`
def xE : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [2, 2]), (5, [4, 4]), (6, [5, 1, 1, 3]), (7, [3]), (8, [2, 9])}
def rE : N ⟶ N := {(1, 1), (1, 7), (2, 2), (3, 3), (4, 4), (5, 5)}
def f1E : N ⟶ N.L := {(1, [4, 2, 3]), (2, []), (3, [2, 3]), (4, [3, 3]), (5, [5, 5]), (6, [6, 2, 2, 4]), (7, [4]), (8, [3, 10])}
def f2E : N ⟶ N.L := {(1, [3, 1, 2]), (1, [3, 7, 2]), (2, []), (3, [1, 2]), (3, [7, 2]), (4, [2, 2]), (5, [4, 4]), (6, [5, 1, 1, 3]), (6, [5, 1, 7, 3]), (6, [5, 7, 1, 3]), (6, [5, 7, 7, 3]), (7, [3])}
def bossE : E ⟶ E := {(1, 0), (2, 0), (3, 1), (4, 3), (5, 3)}
def kidsE : E ⟶ E.L := {(0, [1, 2]), (1, [3]), (2, []), (3, [4, 5]), (4, []), (5, []), (6, [])}
def sSE : E ⟶ N := {(0, 4), (1, 1), (2, 7)}
def szE : E ⟶ N := {(0, 6), (1, 4), (2, 1), (3, 3), (4, 1), (5, 1), (6, 1)}

/--
warning: #rel_compile: no `Rel.Lang.Test.kernMap.kids.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernMap.S.den`: simp leaves the run term's side with [Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernMap.sz.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernMap.sS.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator, Rel.Lang.sumAt]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.x.map Tab.toList).isPerm (← prog.xE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.r.map Tab.toList).isPerm (← prog.rE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f1.map Tab.toList).isPerm (← prog.f1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f2.map Tab.toList).isPerm (← prog.f2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.boss.map Tab.toList).isPerm (← prog.bossE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.kids.map Tab.toList).isPerm (← prog.kidsE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.sS.map Tab.toList).isPerm (← prog.sSE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.sz.map Tab.toList).isPerm (← prog.szE.map Tab.toList))).toOption == some true
#guard (prog.z.map Tab.toList).toOption == some []
#guard (prog.f3.map Tab.toList).toOption == some []

-- not vacuous: the kernel tables have rows where the input does, none on the empty demand
#guard [prog.f1, prog.f2].all fun d => (d.map (·.n.toNat != 0)).toOption == some true
#guard (prog.f3.map (·.n.toNat)).toOption == some 0
#guard (prog.sz.map (·.n.toNat != 0)).toOption == some true

end Rel.Lang.Test.kernMap
