module public import Rel.Lang.RelCompile
public import Rel.Programs.CSP
 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.CSP  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

namespace Rel.Programs.csp
open Rel Rel.Prog Rel.Prelude

#rel_compile prog from Rel.Programs.CSP


end Rel.Programs.csp
