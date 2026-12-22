module public import Rel.Lang.Test.DenRead public meta import Rel.Lang.Test.DenRead @[expose] public section

/-! A pair an imported module holds (`Test.DenRead`'s `two` and `twice`) is read, never stated again. -/

namespace Rel.Lang.Test.DenReuse
open Rel.Lang.Test.DenPairs

#rel_den prog.two
#rel_den prog.three

/-- info: three.den three.rel -/
#guard_msgs in
#pairs_here prog

end Rel.Lang.Test.DenReuse
