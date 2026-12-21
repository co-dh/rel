module 
public import Rel.Programs.Edit
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Edit public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section
set_option rel_compile.plan true

namespace Rel.Programs.Edit
open Rel Rel.Prog Rel.Prelude

#guard_msgs in
#rel_compile prog from Rel.Programs.Edit


end Rel.Programs.Edit
