import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

rel_module

/-! The blocks world at the bench size: counts 0…27.

A state is the set of its (block, support) pairs, a block on the table resting on itself; `mem`, a state's pairs, is
the family of all states. A condition `G ⊑ S` is written as the relation of its counterexamples `G - S`, and the
states where it holds are those outside its domain. -/

namespace Rel.Programs.blocks
open Rel Rel.Prog Rel.Prelude

/-- The blocks: A = 0, B = 1, C = 2. -/
abbrev X : Obj := Obj.long
def X.U : X ⟶ X := range 0 2
/-- Counts: a bound fixed before the search. -/
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 27
/-- A state: the set of its pairs. -/
abbrev St : Obj := (X × X).P

/-- C on A, A and B on the table. -/
def S₀ : X ⟶ X := {(2,0),(0,0),(1,1)}
/-- A on B, B on C. -/
def G : X ⟶ X := {(0,1),(1,2)}

/-- b rests on another block. -/
def R (S : X ⟶ X) : X ⟶ X := S - 𝟙
/-- The moves allowed: neither the block moved nor its target has a block on it. -/
def M (S : X ⟶ X) : X ⟶ X := X.U ≫ ⊤ ≫ X.U - ((R S)° ≫ ⊤ ≫ X.U ⊔ X.U ≫ ⊤ ≫ R S)
/-- The state after the move `p`. -/
def S' (S p : X ⟶ X) : X ⟶ X := (S - p ≫ ⊤ ≫ X.U) ⊔ p
/-- The goal's pairs `S` lacks: `S` holds the goal outside its domain. -/
def h (S : X ⟶ X) : X ⟶ X := G - S

/-- A state's pairs. -/
def mem : St ⟶ X × X := elems ≫ ∋
/-- A state, each move it allows. -/
def c : St ⟶ St × (X × X) := ⟨𝟙, M⟪mem⟫⟩
/-- The pairs the move leads to. -/
def lead : St × (X × X) ⟶ X × X := S'⟪π₁ ≫ mem, π₂⟫
/-- One move. -/
def t : St ⟶ St := c ≫ Λ lead
/-- The start state. -/
def s₀ : St ⟶ St := ran (Λ (X.U ≫ ⊤ ≫ X.U ≫ ⟨𝟙, S₀⟩))
/-- The array 0…27, one fold round each. -/
def r : Obj.one ⟶ N.L := Λ (⊤ ≫ N.U) ≫ elems
/-- `(s,k)`: `s` is `k` steps of `B` from a state of the coreflexive `D`. -/
def steps (D B : St ⟶ St) : St × N ⟶ St × N :=
  ran (r ≫ ⦇(D ≫ (⊤ : St ⟶ Obj.one))° ≫ ⟨𝟙, ⊤ ≫ N.U ≫ {(0,0)}⟩, π₁ ⊔ π₁ ≫ ⟨π₁ ≫ B, π₂ ≫ succ N.U⟩⦈)
/-- The reachable states. -/
def Q : St ⟶ St := ran (steps s₀ t ≫ π₁)
/-- The reachable states holding `G`. -/
def H : St ⟶ St := Q - dom h⟪mem⟫
/-- Each state with each walk length to `H`. -/
def C : St × N ⟶ St × N := steps H (Q ≫ t)°
def W : St ⟶ N := (C ≫ π₁)° ≫ C ≫ π₂
/-- The distance to the goal. -/
def δ : St ⟶ N := Λ W ≫ elems ≫ est (leq N.U)
/-- The moves that take the distance down by one. -/
def K : St ⟶ St × (X × X) := Q ≫ c ≫ dom ((Λ lead ≫ δ ≫ succ N.U) ⊓ (π₁ ≫ δ))
/-- Moves in lexicographic order. -/
def prec : X × X ⟶ X × X := (π₁ ≫ «<» X.U ≫ π₁°) ⊔ ((π₁ ≫ π₁°) ⊓ (π₂ ≫ leq X.U ≫ π₂°))
/-- The move chosen in each state. -/
def σ : St ⟶ X × X := Λ (K ≫ π₂) ≫ elems ≫ est prec
/-- The state it leads to. -/
def nx : St ⟶ St := ⟨dom σ, σ⟩ ≫ Λ lead
/-- The chosen path, with each state's step. -/
def Z : St × N ⟶ St × N := steps s₀ nx
/-- The k-th state. -/
def ζ : N ⟶ St := (Z ≫ π₂)° ≫ Z ≫ π₁
/-- The k-th move. -/
def plan : N ⟶ X × X := ζ ≫ σ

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
warning: #rel_compile: no `Rel.Programs.blocks.H.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra]
---
warning: #rel_compile: no `Rel.Programs.blocks.C.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra]
---
warning: #rel_compile: no `Rel.Programs.blocks.W.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra]
---
warning: #rel_compile: no `Rel.Programs.blocks.δ.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.K.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.prec.den`: simp leaves the run term's side with [Eq, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.blocks.σ.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.nx.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.Z.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.ζ.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.blocks.plan.den`: simp leaves the run term's side with [Rel.Lang.flatDen, GeneralizedCoheytingAlgebra.toLattice, CoheytingAlgebra.toGeneralizedCoheytingAlgebra, BiheytingAlgebra.toCoheytingAlgebra, BooleanAlgebra.toBiheytingAlgebra, Rel.Lang.estDen] -/
#guard_msgs in
#rel_compile prog

-- C to the table, B onto C, A onto B; 13 reachable states
#guard (prog.plan.map Tab.toList).toOption == some [(0, (2, 2)), (1, (1, 2)), (2, (0, 1))]
#guard (prog.Q.map Tab.toList).toOption.map List.length == some 13

end Rel.Programs.blocks
