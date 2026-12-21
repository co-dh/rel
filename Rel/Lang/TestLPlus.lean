module public import Rel.Lang.RelCompile
 public meta import Rel.Lang.RelCompile  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! SET-TYPE step 5: the non-empty lists `A.L⁺` are `Obj.nonEmpty A`, no array: `toList` and `toNonEmpty` convert,
    and its sum is `toList` then a fold, checked by value. Not ported from the old `rel_program`: the `α`
    rows at `L⁺` (`al`, `L(cp P(al))`) are the prelude's `lplus` relator, whose laws `ListFixCalc` proves
    (`lplusToList`, `alSolve`); `lplusArr`'s refusal of `[A]` where `L⁺(A)` is expected is now Lean's type error. -/

rel_module

namespace Rel.Lang.TestLPlus
open Rel Rel.Prog

abbrev Num : Obj := Obj.long
abbrev K : Obj := Obj.one
def x : K ⟶ Num.L.L := {((), [[1, 2], [3]])}
def l : K ⟶ Num.L := {((), [1, 2, 3])}
/-- `x toNonEmpty toList = x`: the round trip through `L⁺` -/
def back : K ⟶ Num.L.L := x ≫ toNonEmpty ≫ toList
/-- `⦇𝟙, plus⦈` over `L⁺ ℕ`, the sum, read after `toList` (`#rel_compile` has no `fold1` row) -/
def lcost : K ⟶ Num := l ≫ toNonEmpty ≫ toList ≫ ⦇{((), 0)}, plus⦈

/--
error: #rel_compile: no `Rel.Lang.TestLPlus.back.den`: #rel_compile reify: `Rel.Lang.TestLPlus.back`: no row law's right side is it: Core.Rel.graph
  Subtype.val
---
error: #rel_compile: no `Rel.Lang.TestLPlus.lcost.den`: #rel_compile reify: `Rel.Lang.TestLPlus.lcost`: no row law's right side is it: Core.Rel.graph
  Subtype.val
-/
#guard_msgs in
#rel_compile prog

#guard reprStr (prog.back.map Tab.toList) == reprStr (prog.x.map Tab.toList)
#guard reprStr (prog.lcost.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (6 : Int))])

end Rel.Lang.TestLPlus
