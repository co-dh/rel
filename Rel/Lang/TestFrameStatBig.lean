module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

/-! Values that leave a bounded object when cubed (7³, 40³): the statistics compute in `F`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat
namespace Big

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
def bt : Obj.long ⟶ N := {(0, 7), (1, 1), (2, 4)}
-- sorted 1 4 7: p = 0.75 gives h = 1.5, (4 + 7)/2 = 5.5; ⌊h⌋ = 1: 4; skewness 0; zScore (x − 4)/3
def bq : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.75)} bt
def bgp : Obj.one ⟶ N := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.75)} bt
def bsk : Obj.one ⟶ F := summarize (L bt ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) bt
def bzs : Obj.long ⟶ F := zScore (𝟙 : Obj.long ⟶ Obj.long) bt
-- 40 0 0 0 0: μ = 8, m2 = 256, m3 = 6144, 6144/16³ = 1.5
def bs5 : Obj.long ⟶ N := {(0, 40), (1, 0), (2, 0), (3, 0), (4, 0)}
def bsk5 : Obj.one ⟶ F := summarize (L bs5 ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) bs5

#rel_compile prog

#guard (prog.bq.map Tab.toList).toOption == some [((), 5.5)]
#guard (prog.bgp.map Tab.toList).toOption == some [((), 4)]
#guard (prog.bsk.map Tab.toList).toOption == some [((), 0.0)]
#guard (prog.bzs.map Tab.toList).toOption == some [(0, 1.0), (1, -1.0), (2, 0.0)]
#guard (prog.bsk5.map Tab.toList).toOption == some [((), 1.5)]

end Big

end Rel.Lang.TestFrameStat
