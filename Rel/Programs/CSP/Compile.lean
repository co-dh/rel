module public import Rel.Lang.RelCompile
public import Rel.Programs.CSP
 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.CSP  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

namespace Rel.Programs.csp
open Rel Rel.Prog Rel.Prelude

-- AC-3's `ν` body runs; the den simp set does not close it yet (an `SDiff` is left over)
#rel_compile prog from Rel.Programs.CSP


end Rel.Programs.csp
