module public import Rel.Lang.Test.DenPairs public meta import Rel.Lang.Test.DenPairs @[expose] public section

/-! `#rel_den` states the pair asked for and its callees', and no other; what it cannot state is an error naming it. -/

namespace Rel.Lang.Test.DenRead
open Rel.Lang.Test.DenPairs

#rel_den prog.two

/-- info: twice.den twice.rel twice_mono two.den two.rel -/
#guard_msgs in
#pairs_here prog

example := @prog.two.den

/-- error: #rel_den: `prog.absent` names no definition of a compiled program: Unknown constant `prog.absent` -/
#guard_msgs in
#rel_den prog.absent

/-- error: #rel_den: `nope.two` names no definition of a compiled program: Unknown constant `nope.two` -/
#guard_msgs in
#rel_den nope.two

/-- error: #rel_den: `Rel.Lang.Test.DenPairs.prog.N`: an object, no definition -/
#guard_msgs in
#rel_den prog.N

/-- error: #rel_den: `Rel.Lang.Test.DenPairs.two` is no definition of a program `#rel_compile` compiled -/
#guard_msgs in
#rel_den DenPairs.two

end Rel.Lang.Test.DenRead
