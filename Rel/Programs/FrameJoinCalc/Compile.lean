module public import Rel.Lang.RelCompile

 public meta import Rel.Lang.RelCompile   @[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc
namespace Rel.Programs.FrameJoinCalc
variable {B D H K P T W : Obj} [OfNat P.El 0]

#rel_compile prog from Rel.Programs.FrameJoinCalc


end Rel.Programs.FrameJoinCalc
