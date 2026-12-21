module 
public import Rel.Programs.Edit
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Edit public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.Edit
open Rel Rel.Prog Rel.Prelude

/--
error: #rel_compile: no `Rel.Programs.Edit.xus.den`: #rel_compile reify: `Rel.Programs.Edit.xus`: no row law's right side is it: Core.Rel.graph
  fun p => List.zip p.1 p.2
---
error: #rel_compile: no `Rel.Programs.Edit.nextcol.den`: #rel_compile reify: `Rel.Programs.Edit.nextcol`: no row law's right side is it: Core.Rel.graph
  fun p => List.zip p.1 p.2
---
error: #rel_compile: no `Rel.Programs.Edit.column.den`: #rel_compile reify: `Rel.Programs.Edit.column`: no row law's right side is it: Core.Rel.graph
  fun p => List.zip p.1 p.2
---
error: #rel_compile: no `Rel.Programs.Edit.mle.den`: #rel_compile reify: `Rel.Programs.Edit.mle`: no row law's right side is it: Core.Rel.graph
  fun p => List.zip p.1 p.2
---
error: #rel_compile: no `Rel.Programs.Edit.Dmle.den`: #rel_compile reify: `Rel.Programs.Edit.Dmle`: no row law's right side is it: Core.Rel.graph
  fun p => List.zip p.1 p.2
---
error: #rel_compile: no `Rel.Programs.Edit.Dmle₁.den`: #rel_compile reify: `Rel.Programs.Edit.Dmle₁`: no row law's right side is it: Core.Rel.graph
  fun p => List.zip p.1 p.2
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Edit


end Rel.Programs.Edit
