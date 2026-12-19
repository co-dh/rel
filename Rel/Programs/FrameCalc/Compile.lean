module

public import Rel.Lang.RelCompile
public import Rel.Programs.FrameCalc
public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

open Rel Rel.Prog Rel.Prelude
namespace Rel.Programs.FrameCalc
variable {A B C D E N S P : Obj} [OfNat P.El 0]

#rel_compile prog from Rel.Programs.FrameCalc


end Rel.Programs.FrameCalc
