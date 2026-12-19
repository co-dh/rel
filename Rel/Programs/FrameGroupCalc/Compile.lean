import Rel.Lang.RelCompile
import Rel.Programs.FrameGroupCalc
import Rel.Programs.FrameCalc.Compile

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc
namespace Rel.Programs.FrameGroupCalc
variable {A B C D P : Obj} [OfNat P.El 0]

#rel_compile prog from Rel.Programs.FrameGroupCalc


end Rel.Programs.FrameGroupCalc
