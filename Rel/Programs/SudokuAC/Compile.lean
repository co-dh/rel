module public import Rel.Lang.RelCompile
public import Rel.Programs.SudokuAC
public import Rel.Lang.Laws.Prog
public import Rel.Programs.CSP.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.SudokuAC public meta import Rel.Lang.Laws.Prog public meta import Rel.Programs.CSP.Compile public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.sudokuac
open Rel Rel.Prog Rel.Prelude Rel.Programs.csp

-- the den simp set closes no literal this large (`unit`, `sol`, `peer`), nor the left division (`s₀`) or AC-3's `ν`
-- body (`s`): all run, their soundness unproved
/--
warning: #rel_compile: no `Rel.Programs.sudokuac.unit.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokuac.peer.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokuac.s₀.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Programs.sudokuac.s.den`: simp: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
---
warning: #rel_compile: no `Rel.Programs.sudokuac.sol.den`: simp leaves the run term's side with [Rel.Rep.rep, Rel.Obj.atom, Prod.fst, Rel.Tab, Bool, Rel.Lang.Gen.relV, USize.ofNat, Rel.Lang.Gen.range, UInt64, UInt64.instOfNat, id, Eq, Option.isSome, Nat, Rel.QAtomicType.width, Bool.true, Eq.refl, Rel.Lang.Gen.atom, List.cons, List.nil]
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.SudokuAC

-- the givens survive, and AC-3 alone solves this puzzle
#guard match prog.g, prog.s with | .ok a, .ok b => a.toList.all b.toList.contains | _, _ => false
#guard match prog.s, prog.sol with
  | .ok a, .ok b => a.toList.all b.toList.contains && b.toList.all a.toList.contains | _, _ => false


end Rel.Programs.sudokuac
