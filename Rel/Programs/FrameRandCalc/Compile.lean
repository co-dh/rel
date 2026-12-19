module

public import Rel.Lang.RelCompile
public import Rel.Programs.FrameRandCalc
public import Rel.Programs.FrameStatCalc.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.FrameRandCalc
public meta import Rel.Programs.FrameStatCalc.Compile

@[expose] public section

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc
namespace Rel.Programs.FrameRandCalc
variable {B C : Obj}

#rel_compile prog from Rel.Programs.FrameRandCalc


end Rel.Programs.FrameRandCalc
