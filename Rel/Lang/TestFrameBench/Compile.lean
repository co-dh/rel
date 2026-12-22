module 
public import Rel.Lang.TestFrameBench
public import Rel.Lang.TestFrameScale.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Lang.TestFrameBench public meta import Rel.Lang.TestFrameScale.Compile @[expose] public section

set_option rel_compile.plan true

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
  Rel.Lang.TestFrameScale
namespace Rel.Lang.TestFrameBench

#guard_msgs in
#rel_compile prog from Rel.Lang.TestFrameBench

#guard (prog.e1.map Tab.toList).toOption == some [(0, ((0, 0), (420, (910, (86680, 20))))), (1, ((0, 1), (520, (1110, (105780, 20))))),
  (2, ((1, 0), (315, (675, (64710, 15))))), (3, ((1, 1), (390, (825, (79110, 15))))),
  (4, ((2, 0), (315, (690, (65460, 15))))), (5, ((2, 1), (390, (840, (79710, 15)))))]
#guard (prog.e3.map Tab.toList).toOption == some []
#guard (prog.e4.map Tab.toList).toOption == some []
#guard (prog.e6.map Tab.toList).toOption == some []
#guard (prog.e13.map Tab.toList).toOption == some [(0, (3, 3)), (1, (1, 1)), (2, (0, 1))]
#guard (prog.cBig.map Tab.toList).toOption == some [((), 1500)]


end Rel.Lang.TestFrameBench
