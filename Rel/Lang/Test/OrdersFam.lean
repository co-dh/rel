module   public import Rel.Programs.Blocks public meta import Rel.Programs.Blocks public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! `Λ(S)est(P)`, `Λ(S)front(P)` with the order `P` a family (`Of`, the order `O` at every reachable state) against
    the order closed, on the reachable states (`est` of a map is the map) and on their complements, where a block has
    two values. These hold on the data, not as laws (`Of` is `O` only on `Q`), so they compare by value. -/

namespace Rel.Programs.ordersFam
open Rel Rel.Prog Rel.Prelude Rel.Programs.blocks

def O : X ⟶ X := {(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)}
def Of : St ⟶ X × X := Q ≫ ⊤ ≫ X.U ≫ ⟨𝟙, O⟩
def lc (S : X ⟶ X) : X ⟶ X := Λ S ≫ est O
def lf (S V : X ⟶ X) : X ⟶ X := Λ S ≫ est V
def tc (S : X ⟶ X) : X ⟶ X.L := Λ S ≫ elems ≫ front O
def tf (S V : X ⟶ X) : X ⟶ X.L := Λ S ≫ elems ≫ front V
def Y (S : X ⟶ X) : X ⟶ X := X.U ≫ ⊤ ≫ X.U - S

def lcm : St ⟶ X × X := Q ≫ lc⟪mem⟫
def qm : St ⟶ X × X := Q ≫ mem
def lfm : St ⟶ X × X := Q ≫ lf⟪mem, Of⟫
def lfy : St ⟶ X × X := Q ≫ lf⟪Y⟪mem⟫, Of⟫
def lcy : St ⟶ X × X := Q ≫ lc⟪Y⟪mem⟫⟫
def tfm : St ⟶ X × X.L := Q ≫ tf⟪mem, Of⟫
def tcm : St ⟶ X × X.L := Q ≫ tc⟪mem⟫
def tfy : St ⟶ X × X.L := Q ≫ tf⟪Y⟪mem⟫, Of⟫
def tcy : St ⟶ X × X.L := Q ≫ tc⟪Y⟪mem⟫⟫
def s₀lf : St ⟶ X × X := s₀ ≫ lf⟪Y⟪mem⟫, Of⟫
def s₀tf : St ⟶ X × X.L := s₀ ≫ tf⟪Y⟪mem⟫, Of⟫

/--
warning: #rel_compile: no `Rel.Programs.ordersFam.Of.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.lc.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.lf.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.tc.den`: simp leaves the run term's side with [Rel.Lang.frontDen, Min.min, Prod, Pi.instMinForall_mathlib, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.tf.den`: simp leaves the run term's side with [Rel.Lang.frontDen, Min.min, Prod, Pi.instMinForall_mathlib, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.lcm.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.qm.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.lfm.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.lfy.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.lcy.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.tfm.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.tcm.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.frontDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.tfy.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.tcy.den`: simp leaves the run term's side with [Rel.Lang.flatDen, Rel.Lang.frontDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.s₀lf.den`: simp leaves the run term's side with [Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Programs.ordersFam.s₀tf.den`: simp leaves the run term's side with [Rel.Lang.flatDen] -/
#guard_msgs in
#rel_compile prog

-- at `s₀` the complement `Y(S₀)` holds two values for each block; `Of` picks the least
#guard (prog.s₀lf.map Tab.toList).toOption.map (·.map (·.2)) == some [(0, 1), (1, 0), (2, 1)]
#guard (prog.s₀tf.map Tab.toList).toOption.map (·.map (·.2)) == some [(0, [1]), (1, [0]), (2, [1])]
-- on the reachable states `Of` is `O`, and `est` of a map is the map
#guard (prog.lcm.map Tab.toList).toOption == (prog.qm.map Tab.toList).toOption
#guard (prog.lfm.map Tab.toList).toOption == (prog.lcm.map Tab.toList).toOption
#guard (prog.lfy.map Tab.toList).toOption == (prog.lcy.map Tab.toList).toOption
#guard (prog.tfm.map Tab.toList).toOption == (prog.tcm.map Tab.toList).toOption
#guard (prog.tfy.map Tab.toList).toOption == (prog.tcy.map Tab.toList).toOption

end Rel.Programs.ordersFam
