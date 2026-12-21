module 
public import Rel.Programs.SudokuAC

public import Rel.Programs.CSP.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.SudokuAC  public meta import Rel.Programs.CSP.Compile public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.sudokuac
open Rel Rel.Prog Rel.Prelude Rel.Programs.csp

-- the den simp set closes no literal this large (`unit`, `sol`, `peer`), nor the left division (`s₀`) or AC-3's `ν`
-- body (`s`): all run, their soundness unproved
#rel_compile prog from Rel.Programs.SudokuAC

-- the givens survive, and AC-3 alone solves this puzzle
#guard match prog.g, prog.s with | .ok a, .ok b => a.toList.all b.toList.contains | _, _ => false
#guard match prog.s, prog.sol with
  | .ok a, .ok b => a.toList.all b.toList.contains && b.toList.all a.toList.contains | _, _ => false


end Rel.Programs.sudokuac
