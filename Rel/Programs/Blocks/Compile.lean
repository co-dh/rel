module 
public import Rel.Programs.Blocks
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Blocks public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.blocks
open Rel Rel.Prog Rel.Prelude

/--
error: rel_program Rel.Programs.blocks.prog: W: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
ζ: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
plan: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: `Rel.Programs.blocks.prog` is declared in the program module Rel.Programs.Blocks.Compile, which has no `rel_module`
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Blocks

-- C to the table, B onto C, A onto B; 13 reachable states
#guard (prog.plan.map Tab.toList).toOption == some [(0, (2, 2)), (1, (1, 2)), (2, (0, 1))]
#guard (prog.Q.map Tab.toList).toOption.map List.length == some 13


end Rel.Programs.blocks
