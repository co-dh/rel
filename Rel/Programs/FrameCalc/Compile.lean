module public import Rel.Lang.RelCompile




 public meta import Rel.Lang.RelCompile      @[expose] public section

open Rel Rel.Prog Rel.Prelude
namespace Rel.Programs.FrameCalc
variable {A B C D E N S P : Obj} [OfNat P.El 0]

#rel_compile prog from Rel.Programs.FrameCalc


end Rel.Programs.FrameCalc
