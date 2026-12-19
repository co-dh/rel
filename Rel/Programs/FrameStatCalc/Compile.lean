module public import Rel.Lang.RelCompile

 public meta import Rel.Lang.RelCompile   @[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc
namespace Rel.Programs.FrameStatCalc
variable {B C D : Obj}

#rel_compile prog from Rel.Programs.FrameStatCalc


end Rel.Programs.FrameStatCalc
