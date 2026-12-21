module 
public import Rel.Programs.FrameJoinCalc
public import Rel.Programs.FrameGroupCalc.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameGroupCalc.Compile @[expose] public section

set_option rel_compile.plan true

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc
namespace Rel.Programs.FrameJoinCalc
variable {B D H K P T W : Obj} [OfNat P.El 0]

#guard_msgs in
#rel_compile prog from Rel.Programs.FrameJoinCalc


end Rel.Programs.FrameJoinCalc
