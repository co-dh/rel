import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

/-! # Minimum domino rotations for equal row (LeetCode 1007)

Each domino is (top, bottom); turning one swaps its faces. The least number of turns that makes all tops equal or all
bottoms equal, `inl ()` (q's -1) when no turning does. The owner's q program:
`dom:{[t;b] c:(inter/) t,'b; $[0=count c; -1; count[t] - max sum each c[0] =/: (t;b)]}`. -/

rel_module

namespace Rel.Programs.Domino
open Rel Rel.Prog Rel.Prelude

/-- a face value and a count -/
abbrev Num : Obj := Obj.long
def Num.U : Num ⟶ Num := range 0 20
/-- a domino (top, bottom) -/
abbrev Dom : Obj := Num × Num

def zero : Obj.one ⟶ Num := {((), 0)}
def one : Obj.one ⟶ Num := {((), 1)}
/-- a domino turned over -/
def swap : Dom ⟶ Dom := ⟨π₂, π₁⟩
/-- rot ≜ 𝟙 ⊔ swap, each choice tagged with its turn count: (d, 0) or (swap d, 1) -/
def rot : Dom ⟶ Dom × Num := ⟨𝟙, ⊤ ≫ zero⟩ ⊔ ⟨swap, ⊤ ≫ one⟩
/-- a list to v when the set of its members is {v}: setify τ° (no empty list) -/
def same : Num.L ⟶ Num := setify ≫ τ°
/-- the turned rows whose tops, or whose bottoms, are all one value -/
def equal : (Dom × Num).L ⟶ (Dom × Num).L := dom (L (π₁ ≫ π₁) ≫ same) ⊔ dom (L (π₁ ≫ π₂) ≫ same)
/-- the number of turns -/
def turns : (Dom × Num).L ⟶ Num := L π₂ ≫ sum
/-- the least turns of an equal row -/
def least : Dom.L ⟶ Num := Λ (L rot ≫ equal ≫ turns) ≫ est (· ≤ ·)
/-- The specification: the least turns, inl when no row is equal. -/
def spec : Dom.L ⟶ Obj.one + Num := least ≫ inr ⊔ (𝟙 - dom least) ≫ ⊤ ≫ inl

/-- step 3's base: turning a domino twice is no turn -/
theorem swapSwap : swap ≫ swap = 𝟙 := calc
  swap ≫ swap = ⟨π₂, π₁⟩ ≫ ⟨π₂, π₁⟩ := by rel_step [swap] rfl
  _ = ⟨π₁, π₂⟩ := by rel_step [] (Core.Rel.rpair_swap (π₂ (A := Num) (B := Num)) (π₁ (A := Num) (B := Num)))
  _ = 𝟙 := by rel_step [] pairFstSnd

/-- the faces of a domino -/
def face : Dom ⟶ Num := π₁ ⊔ π₂
/-- q's (inter/) t,'b: the faces of the first domino, kept while every later one has them. A loop, not a fold: its
    seed is the first domino's faces, which no constant seed carries. -/
def common : Dom.L ⟶ Num.P := ⟨«at» 0 ≫ Λ face, 𝟙⟩ ≫ loop (Λ (π₁ ≫ elems ≫ ∋ ⊓ π₂ ≫ face))
/-- q's sum v =/: f each: (v, k) and a domino to (v, k+1) when its f-face is v. A loop: the step reads v. -/
def hit (f : Dom ⟶ Num) : (Num × Num) × Dom ⟶ Num × Num :=
  ⟨π₁ ≫ π₁, dom (π₁ ≫ π₁ ⊓ π₂ ≫ f) ≫ π₁ ≫ π₂ ≫ succ Num.U ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂ ≫ f)) ≫ π₁ ≫ π₂⟩
def count (f : Dom ⟶ Num) : Num × Dom.L ⟶ Num := ⟨⟨π₁, ⊤ ≫ zero⟩, π₂⟩ ≫ loop (hit f) ≫ π₂
/-- q's c[0] -/
def first : Dom.L ⟶ Num := common ≫ elems ≫ «at» 0
/-- q's count[t] - max sum each c[0] =/: (t;b) -/
def turnsAt : Num × Dom.L ⟶ Num := ⟨π₂ ≫ Row.length, Λ (count π₁ ⊔ count π₂) ≫ est (· ≥ ·)⟩ ≫ minus
/-- The program, the owner's q `dom`. -/
def domino : Dom.L ⟶ Obj.one + Num := ⟨first, 𝟙⟩ ≫ turnsAt ≫ inr ⊔ (𝟙 - dom first) ≫ ⊤ ≫ inl

/-- LeetCode's two examples and two equal dominoes -/
def x : Obj.long ⟶ Dom.L := {(0, [(2, 5), (1, 2), (2, 6), (4, 2), (2, 3), (2, 2)]),
  (1, [(3, 3), (5, 6), (1, 3), (2, 3), (3, 4)]), (2, [(1, 1), (1, 1)])}
def xSpec : Obj.long ⟶ Obj.one + Num := x ≫ spec
def xDomino : Obj.long ⟶ Obj.one + Num := x ≫ domino
/-- the 80 rows of 2 and 3 dominoes over the faces {1,2}, keyed 0…79, in four literals (one is too large to elaborate) -/
def small0 : Obj.long ⟶ Dom.L := {(0, [(1, 1), (1, 1)]), (1, [(1, 1), (1, 2)]), (2, [(1, 1), (2, 1)]),
  (3, [(1, 1), (2, 2)]), (4, [(1, 2), (1, 1)]), (5, [(1, 2), (1, 2)]), (6, [(1, 2), (2, 1)]),
  (7, [(1, 2), (2, 2)]), (8, [(2, 1), (1, 1)]), (9, [(2, 1), (1, 2)]), (10, [(2, 1), (2, 1)]),
  (11, [(2, 1), (2, 2)]), (12, [(2, 2), (1, 1)]), (13, [(2, 2), (1, 2)]), (14, [(2, 2), (2, 1)]),
  (15, [(2, 2), (2, 2)]), (16, [(1, 1), (1, 1), (1, 1)]), (17, [(1, 1), (1, 1), (1, 2)]),
  (18, [(1, 1), (1, 1), (2, 1)]), (19, [(1, 1), (1, 1), (2, 2)])}
def small1 : Obj.long ⟶ Dom.L := {(20, [(1, 1), (1, 2), (1, 1)]), (21, [(1, 1), (1, 2), (1, 2)]),
  (22, [(1, 1), (1, 2), (2, 1)]), (23, [(1, 1), (1, 2), (2, 2)]), (24, [(1, 1), (2, 1), (1, 1)]),
  (25, [(1, 1), (2, 1), (1, 2)]), (26, [(1, 1), (2, 1), (2, 1)]), (27, [(1, 1), (2, 1), (2, 2)]),
  (28, [(1, 1), (2, 2), (1, 1)]), (29, [(1, 1), (2, 2), (1, 2)]), (30, [(1, 1), (2, 2), (2, 1)]),
  (31, [(1, 1), (2, 2), (2, 2)]), (32, [(1, 2), (1, 1), (1, 1)]), (33, [(1, 2), (1, 1), (1, 2)]),
  (34, [(1, 2), (1, 1), (2, 1)]), (35, [(1, 2), (1, 1), (2, 2)]), (36, [(1, 2), (1, 2), (1, 1)]),
  (37, [(1, 2), (1, 2), (1, 2)]), (38, [(1, 2), (1, 2), (2, 1)]), (39, [(1, 2), (1, 2), (2, 2)])}
def small2 : Obj.long ⟶ Dom.L := {(40, [(1, 2), (2, 1), (1, 1)]), (41, [(1, 2), (2, 1), (1, 2)]),
  (42, [(1, 2), (2, 1), (2, 1)]), (43, [(1, 2), (2, 1), (2, 2)]), (44, [(1, 2), (2, 2), (1, 1)]),
  (45, [(1, 2), (2, 2), (1, 2)]), (46, [(1, 2), (2, 2), (2, 1)]), (47, [(1, 2), (2, 2), (2, 2)]),
  (48, [(2, 1), (1, 1), (1, 1)]), (49, [(2, 1), (1, 1), (1, 2)]), (50, [(2, 1), (1, 1), (2, 1)]),
  (51, [(2, 1), (1, 1), (2, 2)]), (52, [(2, 1), (1, 2), (1, 1)]), (53, [(2, 1), (1, 2), (1, 2)]),
  (54, [(2, 1), (1, 2), (2, 1)]), (55, [(2, 1), (1, 2), (2, 2)]), (56, [(2, 1), (2, 1), (1, 1)]),
  (57, [(2, 1), (2, 1), (1, 2)]), (58, [(2, 1), (2, 1), (2, 1)]), (59, [(2, 1), (2, 1), (2, 2)])}
def small3 : Obj.long ⟶ Dom.L := {(60, [(2, 1), (2, 2), (1, 1)]), (61, [(2, 1), (2, 2), (1, 2)]),
  (62, [(2, 1), (2, 2), (2, 1)]), (63, [(2, 1), (2, 2), (2, 2)]), (64, [(2, 2), (1, 1), (1, 1)]),
  (65, [(2, 2), (1, 1), (1, 2)]), (66, [(2, 2), (1, 1), (2, 1)]), (67, [(2, 2), (1, 1), (2, 2)]),
  (68, [(2, 2), (1, 2), (1, 1)]), (69, [(2, 2), (1, 2), (1, 2)]), (70, [(2, 2), (1, 2), (2, 1)]),
  (71, [(2, 2), (1, 2), (2, 2)]), (72, [(2, 2), (2, 1), (1, 1)]), (73, [(2, 2), (2, 1), (1, 2)]),
  (74, [(2, 2), (2, 1), (2, 1)]), (75, [(2, 2), (2, 1), (2, 2)]), (76, [(2, 2), (2, 2), (1, 1)]),
  (77, [(2, 2), (2, 2), (1, 2)]), (78, [(2, 2), (2, 2), (2, 1)]), (79, [(2, 2), (2, 2), (2, 2)])}
def small : Obj.long ⟶ Dom.L := small0 ⊔ small1 ⊔ small2 ⊔ small3
def smallSpec : Obj.long ⟶ Obj.one + Num := small ≫ spec
def smallDomino : Obj.long ⟶ Obj.one + Num := small ≫ domino

-- the den simp set closes neither the sum, the loops nor the set rows these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.Domino.swap.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.rot.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.same.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, List.cons, List.nil, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.equal.den`: simp leaves the run term's side with [List.cons, List.nil, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.turns.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.Domino.least.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, List.cons, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.spec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, List.cons, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.face.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.common.den`: simp leaves the run term's side with [Rel.Obj.arr, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.loopDen]
---
warning: #rel_compile: no `Rel.Programs.Domino.count.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Core.Rel.rprodMap]
---
warning: #rel_compile: no `Rel.Programs.Domino.first.den`: simp leaves the run term's side with [Rel.Obj.arr, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, OfNat.ofNat, Int64, Int64.instOfNat, Rel.Lang.atOn, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Core.Rel.rprodMap]
---
warning: #rel_compile: no `Rel.Programs.Domino.turnsAt.den`: simp leaves the run term's side with [Rel.Core.Rel.rprodMap, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.domino.den`: simp leaves the run term's side with [Rel.Lang.atOn, Rel.Core.Rel.rprodMap, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xDomino.den`: simp leaves the run term's side with [Rel.Lang.atOn, Rel.Core.Rel.rprodMap, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallDomino.den`: simp leaves the run term's side with [Rel.Lang.atOn, Rel.Core.Rel.rprodMap, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
-/
#guard_msgs in
#rel_compile prog

-- f[2 1 2 4 2 2;5 2 6 2 3 2]=2, f[3 5 1 2 3;3 6 3 3 4]=-1, f[1 1;1 1]=0, on the specification and the program
#guard prog.xSpec.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0)]
#guard prog.xDomino.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0)]
-- the program against the specification on every small row
#guard (do let a ← prog.smallSpec; let b ← prog.smallDomino; pure (a.toList == b.toList && a.toList.length == 80)) == .ok true

end Rel.Programs.Domino
