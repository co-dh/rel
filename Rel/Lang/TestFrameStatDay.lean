module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

/-! A date column (days since 1970-01-01): sorted 2021.12.29 (18990) 2022.01.08 (19000) 2022.01.13 (19005);
    p = 0.5 gives h = 1, p = 1 the last. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat
namespace Day

abbrev D : Obj := .atom .date
def dd : Obj.long ⟶ D := {(0, 19000), (1, 19005), (2, 18990)}
def d5 : Obj.one ⟶ D := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} dd
def d1 : Obj.one ⟶ D := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 1.0)} dd

#rel_compile prog

#guard (prog.d5.map Tab.toList).toOption == some [((), 19000)]
#guard (prog.d1.map Tab.toList).toOption == some [((), 19005)]


end Day

end Rel.Lang.TestFrameStat
