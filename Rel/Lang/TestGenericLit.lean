module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

rel_module

/-! A numeral literal in the body of a definition called with other arguments: `inc` and `quantile` (standing in for
    the frame library's, with its parameter shape) at `Obj.long`. Expected rows by hand: `inc` adds
    1 to 5; `percentile` adds 100 to 5, `a` takes 105 to 7, `s` takes 7 to 3. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Lang.TestGenericLit

def inc (y : Obj.one ⟶ Obj.long) : Obj.one ⟶ Obj.long := pair y ({((), 1)} : Obj.one ⟶ Obj.long) ≫ plus
def quantile (p d : Obj.one ⟶ Obj.long) (a s : Obj.long ⟶ Obj.long) : Obj.one ⟶ Obj.long := pair p d ≫ plus ≫ a ≫ s
def percentile (p : Obj.one ⟶ Obj.long) (a s : Obj.long ⟶ Obj.long) : Obj.one ⟶ Obj.long := quantile p ({((), 100)} : Obj.one ⟶ Obj.long) a s
def x : Obj.one ⟶ Obj.long := ({((), 5)} : Obj.one ⟶ Obj.long)
def a : Obj.long ⟶ Obj.long := {(105, 7), (6, 9)}
def s : Obj.long ⟶ Obj.long := {(7, 3)}
def i : Obj.one ⟶ Obj.long := inc x
def pc : Obj.one ⟶ Obj.long := percentile x a s

#rel_compile prog

#guard (prog.i.map Tab.toList).toOption == some [((), 6)]
#guard (prog.pc.map Tab.toList).toOption == some [((), 3)]

end Rel.Lang.TestGenericLit
