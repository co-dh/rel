module

public import Rel.Lang.RelCompile
public import Rel.Programs.Edit
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Edit
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

namespace Rel.Programs.Edit
open Rel Rel.Prog Rel.Prelude

#rel_compile prog from Rel.Programs.Edit


end Rel.Programs.Edit
