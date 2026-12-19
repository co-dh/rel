module   public import Rel.Lang.TestFrameQuery public meta import Rel.Lang.TestFrameQuery public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! n = 10⁵, Q4 alone: T = 10⁴ rows per key, each key's total 0+…+9999. -/

open Rel Rel.Prog Rel.Prelude Rel.Lang.TestFrameScale Rel.Lang.TestFrameQuery

namespace Bench.FrameQuery

def c4 : Obj.long ⟶ Obj.long × Obj.long := q4 (ticks d5)
def c4E : Obj.long ⟶ Obj.long × Obj.long := q4E d5 {((), 10000)}
def c4t : Obj.long ⟶ Obj.long × Obj.long := q4t c4
def c4tE : Obj.long ⟶ Obj.long × Obj.long := q4tE {((), 49995000)}

#rel_compile prog

#guard (do pure ((← prog.c4.map Tab.toList).isPerm (← prog.c4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.c4t.map Tab.toList).isPerm (← prog.c4tE.map Tab.toList))).toOption == some true

end Bench.FrameQuery
