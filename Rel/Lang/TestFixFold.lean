module public import Rel.Lang.RelCompile
 public meta import Rel.Lang.RelCompile  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! LF-6b: the fold's direction, checked by value: with the step `π₂`, the right fold `⦇e, f⦈ʳ` (`f` on `(x, acc)`)
    keeps the seed, the left fold `⦇e, f⦈` (`f` on `(acc, x)`) the last member. Not ported from the old file: its
    `run_meta` checks of the text elaborator (`elabE`, `fixSource`) and `fixFoldSugar`'s `⦇e, S⦈ = ⦇[e, S]⦈`,
    which test the text front end; a Lean fold has one notation per direction. -/

rel_module

namespace Rel.Lang.TestFixFold
open Rel Rel.Prog

abbrev Num : Obj := Obj.long
abbrev K : Obj := Obj.one
def x : K ⟶ Num.L := {((), [1, 2, 3])}
def sR : K ⟶ Num := x ≫ ⦇{((), 0)}, π₂⦈ʳ
def sL : K ⟶ Num := x ≫ ⦇{((), 0)}, π₂⦈

#rel_compile prog

#guard reprStr (prog.sR.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (0 : Int))])
#guard reprStr (prog.sL.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (3 : Int))])

end Rel.Lang.TestFixFold
