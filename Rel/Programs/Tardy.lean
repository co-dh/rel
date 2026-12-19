module public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
-- `perm° = perm` (`permRecip`), which `#rel_compile` reads for the converse of `perm`
public import Rel.Lang.PreludeLeanDen public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.PreludeLeanDen @[expose] public section

/-! # Minimum tardiness

B&dM §10.3 (diag/aop/10-greedy.typ, "tardy"; companion §10.3, pp.144-149): jobs with a completion time `ct`, a due date
`dt` and a weight `wt`; a schedule is a list of jobs, the penalty of its last job `(completion − due) × weight`, its
cost the largest penalty of its prefixes (0 for none). The greedy program puts last a job of least penalty and schedules
the rest the same way. `Num` is a signed `long` (an early job's penalty is negative), as knapsack's (owner R). -/

rel_module

namespace Rel.Programs.tardy
open Rel Rel.Prog Rel.Prelude

/-- times, dates, weights, penalties and costs -/
abbrev Num : Obj := Obj.long
def Num.U : Num ⟶ Num := range (-60) 60
/-- a job, by its number -/
abbrev Job : Obj := Obj.long
/-- the instances -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
abbrev K.a : K.El := 0
abbrev K.b : K.El := 1

/-- companion tardy-run (p.149): a, the jobs 2 0 1, listed ascending by `Λ`; b, job 0 alone -/
def X : K ⟶ Job.L := Λ ({(K.a, 0), (K.a, 1), (K.a, 2), (K.b, 0)} : K ⟶ Job) ≫ elems
/-- tardy-run: completion times, `(1,6) (2,3) (3,4)` the (ct, dt) of jobs 2 0 1 -/
def ct : Job ⟶ Num := {(0, 2), (1, 3), (2, 1)}
/-- tardy-run: due dates -/
def dt : Job ⟶ Num := {(0, 3), (1, 4), (2, 6)}
/-- tardy-run: unit weights -/
def wt : Job ⟶ Num := {(0, 1), (1, 1), (2, 1)}

/-- tardy-defn: `sum(L(ct))`, the completion time of a schedule -/
def ctsum : Job.L ⟶ Num := L ct ≫ sum
/-- tardy-defn: `penalty(xs, j) = (ctsum(xs) + ct(j) − dt(j)) × wt(j)` -/
def penalty : Job.L × Job ⟶ Num := ⟨⟨⟨π₁ ≫ ctsum, π₂ ≫ ct⟩ ≫ plus, π₂ ≫ dt⟩ ≫ minus, π₂ ≫ wt⟩ ≫ Row.times
/-- tardy-defn: `bmax`, the larger of two -/
def bmax : Num × Num ⟶ Num := Row.max
/-- tardy-defn: the step of `⟨cost, ctsum⟩`: from the cost and completion time of `xs` and the job `j`, those of
    `xs ⧺ [j]`; tupled because `penalty` reads `ctsum(xs)` (banana split) -/
def costStep : (Num × Num) × Job ⟶ Num × Num :=
  ⟨⟨π₁ ≫ π₁, ⟨⟨⟨π₁ ≫ π₂, π₂ ≫ ct⟩ ≫ plus, π₂ ≫ dt⟩ ≫ minus, π₂ ≫ wt⟩ ≫ Row.times⟩ ≫ bmax, ⟨π₁ ≫ π₂, π₂ ≫ ct⟩ ≫ plus⟩
/-- tardy-defn: `cost [] = 0`, `cost (xs ⧺ [j]) = bmax (cost xs, penalty (xs, j))` -/
def cost : Job.L ⟶ Num := foldL ({((), (0, 0))} : Obj.one ⟶ Num × Num) costStep ≫ π₁

/-- tardy-run `cands`: one job taken out of the list to go last, and the rest (`snag°` read on a list) -/
def cands : Job.L ⟶ Job.L × Job := cat° ≫ (𝟙 × cons°) ≫ ⟨⟨π₁, π₂ ≫ π₂⟩ ≫ cat, π₂ ≫ π₁⟩
/-- tardy-laws: `pick ⊑ snag° est(Q')`, a candidate of least penalty; tardy-defn `Q' = penalty ≤ penalty°` (the
    candidate's last job has no larger penalty) written in place: `penalty°`, the converse of a fold, runs only tested on
    the pairs `est` meets, so `Q'` alone has no table -/
def pick : Job.L ⟶ Job.L × Job := Λ cands ≫ est (penalty ≫ leq Num.U ≫ penalty°)

/-- tardy-run run_pen: each candidate's last job and its penalty -/
def pens : K ⟶ Job × Num := X ≫ cands ≫ ⟨π₂, penalty⟩
/-- tardy-run run_chosen -/
def chosen : K ⟶ Job.L × Job := X ≫ pick
/-- tardy-run run_cost: the cost of the book's schedule `[0, 1, 2]` (job 1 ends at 5, one past its due date 4), and of
    `[0]` -/
def schedCost : K ⟶ Num := ({(K.a, [0, 1, 2]), (K.b, [0])} : K ⟶ Job.L) ≫ cost

-- the den simp set closes neither the sums, the list append nor the folds these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.tardy.X.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.tardy.ctsum.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, Int.le, Neg.neg, Int, Int.instNegInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Programs.tardy.penalty.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Neg.neg, Int, Int.instNegInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.tardy.bmax.den`: simp leaves the run term's side with [Relation.Comp, Rel.Obj.El, Rel.Obj.prod, Min.min, Rel, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, Neg.neg, Int.instNegInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Programs.tardy.costStep.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, Neg.neg, Int.instNegInt, instOfNat, Int64.toInt, Min.min, Pi.instMinForall_mathlib, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.tardy.cost.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Neg.neg, Int, Int.instNegInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.tardy.cands.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.tardy.pick.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.tardy.pens.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Neg.neg, Int.instNegInt]
---
warning: #rel_compile: no `Rel.Programs.tardy.chosen.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.tardy.schedCost.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.Rel.corefl, And, Int.le, Neg.neg, Int, Int.instNegInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
-/
#guard_msgs in
#rel_compile prog

#guard prog.pens.map Tab.toList == .ok [(K.a, (0, 3)), (K.a, (1, 2)), (K.a, (2, 0)), (K.b, (0, -1))]
#guard prog.chosen.map Tab.toList == .ok [(K.a, ([0, 1], 2)), (K.b, ([], 0))]
#guard prog.schedCost.map Tab.toList == .ok [(K.a, 1), (K.b, 0)]

end Rel.Programs.tardy
