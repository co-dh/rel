module 
public import Rel.Programs.Blocks
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Blocks public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.blocks
open Rel Rel.Prog Rel.Prelude

/--
error: #rel_compile: no `Rel.Programs.blocks.c.den`: #rel_compile reify: `Rel.Programs.blocks.c`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.lead.den`: #rel_compile reify: `Rel.Programs.blocks.lead`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.t.den`: #rel_compile reify: `Rel.Programs.blocks.t`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.Q.den`: #rel_compile reify: `Rel.Programs.blocks.Q`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.H.den`: #rel_compile reify: `Rel.Programs.blocks.H`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.C.den`: #rel_compile reify: `Rel.Programs.blocks.C`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.W.den`: #rel_compile reify: `Rel.Programs.blocks.W`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.δ.den`: #rel_compile reify: `Rel.Programs.blocks.δ`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.K.den`: #rel_compile reify: `Rel.Programs.blocks.K`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.σ.den`: #rel_compile reify: `Rel.Programs.blocks.σ`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.nx.den`: #rel_compile reify: `Rel.Programs.blocks.nx`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.Z.den`: #rel_compile reify: `Rel.Programs.blocks.Z`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.ζ.den`: #rel_compile reify: `Rel.Programs.blocks.ζ`: no row law's right side is it: ρ
  0 X X
---
error: #rel_compile: no `Rel.Programs.blocks.plan.den`: #rel_compile reify: `Rel.Programs.blocks.plan`: no row law's right side is it: ρ
  0 X X
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Blocks

-- C to the table, B onto C, A onto B; 13 reachable states
#guard (prog.plan.map Tab.toList).toOption == some [(0, (2, 2)), (1, (1, 2)), (2, (0, 1))]
#guard (prog.Q.map Tab.toList).toOption.map List.length == some 13


end Rel.Programs.blocks
