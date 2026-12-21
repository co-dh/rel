module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.Hom public meta import Rel.Lang.Hom @[expose] public section

/-! # Constraint propagation (AIMA §6.2), the definitions the Sudoku programs share

`AC3` is compiled here once, in the program `csp`; a module that opens `Rel.Programs.csp` calls it instead of
expanding its body. `SudokuAC` traces one arc of it on a board. -/

rel_module

namespace Rel.Programs.csp
open Rel Rel.Prog Rel.Prelude

/-- AIMA REVISE on every arc of `A` at once, iterated: AC-3 (arc consistency, Mackworth's algorithm 3), the largest
`X ⊑ s` with every arc supported; `U`, `V` the universes of `B`, `D` the division reads (owner G) -/
def AC3 {B D : Obj} (U : B ⟶ B) (V : D ⟶ D) (A : B ⟶ B) (C : D ⟶ D) (s : B ⟶ D) : B ⟶ D :=
  Core.Rel.nu fun X => s ⊓ U ≫ (A \ (X ≫ C)) ≫ V

end Rel.Programs.csp
