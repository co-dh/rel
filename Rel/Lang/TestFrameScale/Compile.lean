module 
public import Rel.Lang.TestFrameScale
public import Rel.Programs.FrameJoinCalc.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Lang.TestFrameScale public meta import Rel.Programs.FrameJoinCalc.Compile @[expose] public section
set_option rel_compile.plan true

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
namespace Rel.Lang.TestFrameScale
variable {P : Obj} [OfNat P.El 0]

#guard_msgs in
#rel_compile prog from Rel.Lang.TestFrameScale

#guard (prog.cXf3.map Tab.toList).toOption == some [((), 500)]
#guard (prog.cJ3.map Tab.toList).toOption == some [((), 500)]
#guard (prog.sJ3.map Tab.toList).toOption == some [((), 12750)]
#guard (do pure ((← prog.ag3.map Tab.toList).isPerm (← prog.ag3E.map Tab.toList))).toOption == some true
#guard (prog.t3.map Tab.toList).toOption == some [((), 124750)]
#guard (prog.dr3.map Tab.toList).toOption == some [((), 374750)]
#guard (prog.r3.map Tab.toList).toOption == some [((), 1495504)]
#guard (do pure ((← prog.ca3.map Tab.toList).isPerm (← prog.ca3E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.fi3.map Tab.toList).isPerm (← prog.fi3E.map Tab.toList))).toOption == some true
#guard (prog.aj3.map Tab.toList).toOption == some [((), 405450)]
#guard (prog.tk3.map Tab.toList).toOption == some [(0, (99, 999)), (1, (98, 998)), (2, (97, 997))]
#guard (do pure ((← prog.sb3.map Tab.toList).isPerm (← prog.sb3E.map Tab.toList))).toOption == some true
#guard (prog.cXfM.map Tab.toList).toOption == some [((), 500)]
#guard (prog.cJM.map Tab.toList).toOption == some [((), 500)]
#guard (prog.sJM.map Tab.toList).toOption == some [((), 12750)]
#guard (do pure ((← prog.agM.map Tab.toList).isPerm (← prog.agME.map Tab.toList))).toOption == some true


end Rel.Lang.TestFrameScale
