module
public import Rel.Lang.Test.DenPairs
public meta import Rel.Lang.Test.DenPairs
@[expose] public section
set_option rel_compile.plan true

rel_module

/-! A definition that calls one an imported program compiled: the callee's pair is stated from that program's input,
    under its name. -/

namespace Rel.Lang.Test.DenCross
open Rel Rel.Prog Rel.Lang.Test.DenPairs

def inc : N ⟶ N := {(1, 2), (2, 3), (3, 4)}
def four : N ⟶ N := thrice inc

#rel_compile prog

#guard (prog.four.map (·.toList)).toOption.isSome

/-- info: -/
#guard_msgs in
#pairs_here Rel.Lang.Test.DenPairs.prog

#rel_den prog.four

/-- info: four.den four.rel -/
#guard_msgs in
#pairs_here prog

/-- info: thrice.den thrice.rel thrice_mono -/
#guard_msgs in
#pairs_here Rel.Lang.Test.DenPairs.prog

end Rel.Lang.Test.DenCross
