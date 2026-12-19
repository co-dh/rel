import Rel.Lang.RelCompile
import Rel.Programs.FrameRandCalc
import Rel.Programs.FrameStatCalc.Compile

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc
namespace Rel.Programs.FrameRandCalc
variable {B C : Obj}

#rel_compile prog from Rel.Programs.FrameRandCalc


end Rel.Programs.FrameRandCalc
