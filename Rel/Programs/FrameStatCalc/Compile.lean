import Rel.Lang.RelCompile
import Rel.Programs.FrameStatCalc
import Rel.Programs.FrameGroupCalc.Compile

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc
namespace Rel.Programs.FrameStatCalc
variable {B C D : Obj}

#rel_compile prog from Rel.Programs.FrameStatCalc


end Rel.Programs.FrameStatCalc
