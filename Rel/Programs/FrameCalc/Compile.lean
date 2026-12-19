import Rel.Lang.RelCompile
import Rel.Programs.FrameCalc
import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean.Compile

open Rel Rel.Prog Rel.Prelude
namespace Rel.Programs.FrameCalc
variable {A B C D E N S P : Obj} [OfNat P.El 0]

#rel_compile prog from Rel.Programs.FrameCalc


end Rel.Programs.FrameCalc
