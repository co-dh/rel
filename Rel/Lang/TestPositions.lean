module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

/-! The row `positions(p)` (dataframe §3.1's `where(dom(xs ≫ p))`): each list to the positions, ascending, of its
    elements in `dom(p)`. Expected rows worked by hand from `positionsL`. -/

rel_module

namespace Rel.Lang.TestPositions
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
def big : N ⟶ N := dom ((«<» N.U)° ≫ ({(2, ())} : N ⟶ Obj.one))
def dup : Obj.one ⟶ N.L := {((), [5, 0, 7, 0, 3, 3])}
def all : Obj.one ⟶ N.L := {((), [3, 4, 5])}
def none : Obj.one ⟶ N.L := {((), [1, 2, 1])}
def pdup : Obj.one ⟶ N.L := dup ≫ positions N.U big
def pall : Obj.one ⟶ N.L := all ≫ positions N.U big
def pnone : Obj.one ⟶ N.L := none ≫ positions N.U big
def nnone : Obj.one ⟶ N := pnone ≫ length N.U
def pempty : Obj.one ⟶ N.L := pnone ≫ positions N.U big
def nempty : Obj.one ⟶ N := pempty ≫ length N.U
def twelve : Obj.one ⟶ N.L := {((), [3, 4, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7])}
def ptwelve : Obj.one ⟶ N.L := twelve ≫ positions N.U big

/--
warning: #rel_compile: no `Rel.Lang.TestPositions.pdup.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator]
---
warning: #rel_compile: no `Rel.Lang.TestPositions.pall.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator]
---
warning: #rel_compile: no `Rel.Lang.TestPositions.pnone.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator]
---
warning: #rel_compile: no `Rel.Lang.TestPositions.nnone.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestPositions.pempty.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator]
---
warning: #rel_compile: no `Rel.Lang.TestPositions.nempty.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestPositions.ptwelve.den`: simp leaves the run term's side with [Rel.positionsL, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable, Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.pdup.map Tab.toList).toOption == some [((), [0, 2, 4, 5])]
#guard (prog.ptwelve.map Tab.toList).toOption == some []
#guard (prog.pall.map Tab.toList).toOption == some [((), [0, 1, 2])]
#guard (prog.nnone.map Tab.toList).toOption == some [((), 0)]
#guard (prog.nempty.map Tab.toList).toOption == some [((), 0)]

-- by hand: `big` keeps 3…9. `5 0 7 0 3 3` keeps positions 0 2 4 5 (the two `3`s each count: positions, not values);
-- `3 4 5` keeps every position; `1 2 1` none, so `pnone` is the empty list (checked by its length: a literal list
-- cannot be empty), and `positions` of that empty input is empty again. `twelve` passes everywhere, but its positions
-- 10 and 11 lie outside `N = 0…9`, so `positions` cut to `N` gives it no list at all (`Tm.positionsDef_den`).

end Rel.Lang.TestPositions
