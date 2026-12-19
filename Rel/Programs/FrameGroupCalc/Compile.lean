module

public import Rel.Lang.RelCompile
public import Rel.Programs.FrameGroupCalc
public import Rel.Programs.FrameCalc.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.FrameGroupCalc
public meta import Rel.Programs.FrameCalc.Compile

@[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc
namespace Rel.Programs.FrameGroupCalc
variable {A B C D P : Obj} [OfNat P.El 0]

#rel_compile prog from Rel.Programs.FrameGroupCalc


end Rel.Programs.FrameGroupCalc
