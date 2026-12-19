module public import Rel.Lang.RelCompile
public import Rel.Programs.CSP
 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.CSP  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

namespace Rel.Programs.csp
open Rel Rel.Prog Rel.Prelude

-- AC-3's `ν` body runs; the den simp set does not close it yet (an `SDiff` is left over)
/--
warning: #rel_compile: no `Rel.Programs.csp.AC3.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Eq, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.CSP


end Rel.Programs.csp
