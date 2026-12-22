module public import Rel.Lang.RelCompile
 public meta import Rel.Lang.RelCompile  public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

rel_module

/-! A `μ` whose arrays grow every round: no fixed point, so its rounds reach the cap and the run reports an error
    in place of a table. -/

open Rel Rel.Prog Rel.Prelude

namespace Bench.MuGrow

abbrev B : Obj := Obj.long
def B.U : B ⟶ B := range 0 1
def r : B ⟶ B.L := {(0, [1])}
def g : B ⟶ B.L := Core.Rel.mu fun X => r ⊔ (pair X r ≫ cat)

-- `#rel_compile` runs `g` and reports the cap in place of its table
/-- error: #rel_compile: `Bench.MuGrow.g`: rel_program Bench.MuGrow.prog.try: g: the μ of Bench.MuGrow.g ran its cap of 1024 rounds without reaching a fixed point -/
#guard_msgs in
#rel_compile prog

end Bench.MuGrow
