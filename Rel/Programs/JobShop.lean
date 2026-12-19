module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

rel_module

/-! # Job-shop scheduling (AIMA §6.1.2)

The car assembly: 15 jobs, each a start time in 0…30; a solution is a map `s : Job ⟶ N` no two of whose
assignments are related by `bad`, the union of the violated binary constraints as one relation on (job, start). -/

namespace Rel.Programs.jobshop
open Rel Rel.Prog Rel.Prelude

/-- The jobs, coded in declaration order: AxleF 0, AxleB 1, WheelRF 2, WheelLF 3, WheelRB 4, WheelLB 5, NutsRF 6,
    NutsLF 7, NutsRB 8, NutsLB 9, CapRF 10, CapLF 11, CapRB 12, CapLB 13, Inspect 14. -/
abbrev Job : Obj := Obj.long
def Job.U : Job ⟶ Job := range 0 14
/-- The start times; `plus` has no value past 30, so 30 is the deadline. -/
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 30

/-! The data: durations, precedence, the one tool the two axles share. -/

def dur : Job ⟶ N := {(0,10),(1,10),(2,1),(3,1),(4,1),(5,1),(6,2),(7,2),(8,2),(9,2),(10,1),(11,1),(12,1),(13,1),(14,3)}
def pre₀ : Job ⟶ Job := {(0,2),(0,3),(1,4),(1,5),(2,6),(3,7),(4,8),(5,9),(6,10),(7,11),(8,12),(9,13)}
/-- Inspect comes after every other job. -/
def pre : Job ⟶ Job := pre₀ ⊔ (Job.U ≫ ⊤ ≫ Job.U ≫ {(14,14)} - 𝟙)
/-- The two axles share one tool. -/
def tool : Job ⟶ Job := {(0,1)}

/-! The constraints as one relation on assignments (job, start). -/

/-- The finish time `m + d(x)`. -/
def fin : Job × N ⟶ N := ⟨π₁ ≫ dur, π₂⟩ ≫ plus
/-- `(x,m)` finishes before `(y,n)` starts. -/
def bef : Job × N ⟶ Job × N := fin ≫ leq N.U ≫ π₂°
/-- Two assignments that conflict. -/
def bad : Job × N ⟶ Job × N := (π₁ ≫ pre ≫ π₁° - bef) ⊔ (π₁ ≫ (tool ⊔ tool°) ≫ π₁° - bef - bef°)

/-! The solver: place the jobs in declaration order, each at its earliest start that conflicts with no placed one. -/

/-- The starts of the job that conflict with no placed one. -/
def cand : (Job × N).L × Job ⟶ N := (π₂ ≫ ⟨𝟙, ⊤⟩ - π₁ ≫ ∋ ≫ bad) ≫ dom fin ≫ π₂
/-- Place the job at its earliest such start. -/
def step : (Job × N).L × Job ⟶ (Job × N).L := ⟨π₁, ⟨π₂, Λ cand ≫ est (leq N.U)⟩⟩ ≫ snoc
/-- The jobs in declaration order. -/
def jobs : Obj.one ⟶ Job.L := Λ ⊤ ≫ elems
def sched : Obj.one ⟶ (Job × N).L := jobs ≫ ⦇nil, step⦈
def s : Job ⟶ N := π₁° ≫ ran (sched ≫ ∋) ≫ π₂

-- the den simp set closes no `est`, `nil`, `plus` or literal bounded by `≤`: these run unproved
/-- warning: #rel_compile: no `Rel.Programs.jobshop.fin.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.jobshop.bef.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.jobshop.bad.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf]
---
warning: #rel_compile: no `Rel.Programs.jobshop.cand.den`: simp leaves the run term's side with [Rel.Obj.arr]
---
warning: #rel_compile: no `Rel.Programs.jobshop.step.den`: simp leaves the run term's side with [Rel.Lang.estDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.jobshop.jobs.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.jobshop.sched.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Lang.estDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Programs.jobshop.s.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Lang.estDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil] -/
#guard_msgs in
#rel_compile prog

-- the schedule AIMA gives: entire, simple, and no two assignments conflict
#guard (prog.s.map Tab.toList).toOption == some [(0, 0), (1, 10), (2, 10), (3, 10), (4, 20), (5, 20), (6, 11), (7, 11),
  (8, 21), (9, 21), (10, 13), (11, 13), (12, 23), (13, 23), (14, 24)]

end Rel.Programs.jobshop
