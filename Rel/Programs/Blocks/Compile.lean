module

public import Rel.Lang.RelCompile
public import Rel.Programs.Blocks
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Blocks
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

namespace Rel.Programs.blocks
open Rel Rel.Prog Rel.Prelude

/--
warning: #rel_compile: no `Rel.Programs.blocks.M.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Programs.blocks.c.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.lead.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair]
---
warning: #rel_compile: no `Rel.Programs.blocks.t.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.s₀.den`: simp leaves the run term's side with [Rel.Obj.set]
---
warning: #rel_compile: no `Rel.Programs.blocks.Q.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.H.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.C.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.W.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.δ.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.K.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.prec.den`: simp leaves the run term's side with [Eq, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.blocks.σ.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.nx.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.Z.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.ζ.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.plan.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen] -/
#guard_msgs in
#rel_compile prog from Rel.Programs.Blocks

-- C to the table, B onto C, A onto B; 13 reachable states
#guard (prog.plan.map Tab.toList).toOption == some [(0, (2, 2)), (1, (1, 2)), (2, (0, 1))]
#guard (prog.Q.map Tab.toList).toOption.map List.length == some 13


end Rel.Programs.blocks
