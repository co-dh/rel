module public import Rel.Lang.RelCompile
public import Rel.Lang.TestFrameQuery
public import Rel.Lang.TestFrameScale.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Lang.TestFrameQuery public meta import Rel.Lang.TestFrameScale.Compile @[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
  Rel.Lang.TestFrameScale
namespace Rel.Lang.TestFrameQuery

#rel_compile prog from Rel.Lang.TestFrameQuery

#guard (prog.a1.map Tab.toList).toOption == some [(0, (49, 4990)), (1, (48, 4980)), (2, (47, 4970))]
#guard (do pure ((← prog.a2.map Tab.toList).isPerm (← prog.a2E.map Tab.toList))).toOption == some true
#guard (prog.a3.map Tab.toList).toOption == some [(0, (0, 61620)), (1, (1, 61750)), (2, (2, 56880)), (3, (3, 57000))]
#guard (do pure ((← prog.a4.map Tab.toList).isPerm (← prog.a4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.a4t.map Tab.toList).isPerm (← prog.a4tE.map Tab.toList))).toOption == some true
#guard (prog.a5.map Tab.toList).toOption == some [((), (500, 12750))]

#guard (prog.b1.map Tab.toList).toOption == some [(0, (49, 499900)), (1, (48, 499800)), (2, (47, 499700))]
#guard (do pure ((← prog.b2.map Tab.toList).isPerm (← prog.b2E.map Tab.toList))).toOption == some true
#guard (prog.b3.map Tab.toList).toOption == some [(0, (0, 6466200)), (1, (1, 6467500)), (2, (2, 5968800)), (3, (3, 5970000))]
#guard (do pure ((← prog.b4.map Tab.toList).isPerm (← prog.b4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.b4t.map Tab.toList).isPerm (← prog.b4tE.map Tab.toList))).toOption == some true
#guard (prog.b5.map Tab.toList).toOption == some [((), (5000, 127500))]


end Rel.Lang.TestFrameQuery
