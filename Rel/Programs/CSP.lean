import Rel.Lang.RelCompile
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

/-! # Constraint propagation (AIMA §6.2), the definitions the Sudoku programs share

`AC3` is compiled here once, in the program `csp`; a module that opens `Rel.Programs.csp` calls it instead of
expanding its body. `SudokuAC` traces one arc of it on a board. -/

rel_module

namespace Rel.Programs.csp
open Rel Rel.Prog Rel.Prelude

/-- AIMA REVISE on every arc of `A` at once, iterated: AC-3 (arc consistency, Mackworth's algorithm 3), the largest
`X ⊑ s` with every arc supported -/
def AC3 {B D : Obj} (A : B ⟶ B) (C : D ⟶ D) (s : B ⟶ D) : B ⟶ D := Core.Rel.nu fun X => s ⊓ A \ (X ≫ C)

-- AC-3's `ν` body runs; the den simp set does not close it yet (an `SDiff` is left over)
/--
warning: #rel_compile: no `Rel.Programs.csp.AC3.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Eq, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
-/
#guard_msgs in
#rel_compile prog

/-- `AC3 A C s` is a fixed point of its body: every arc of the result is supported by the result. -/
theorem AC3Fix {B D : Obj} (A : B ⟶ B) (C : D ⟶ D) (s : B ⟶ D) : AC3 A C s = s ⊓ A \ (AC3 A C s ≫ C) := calc
  AC3 A C s = s ⊓ A \ (AC3 A C s ≫ C) := by
    rel_step [AC3] (nuLdivFix s A C)

end Rel.Programs.csp
