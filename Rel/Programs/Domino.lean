module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Programs.Aop.A5_1
public import Rel.Lang.PreludeLeanDen
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Programs.Aop.A5_1
public meta import Rel.Lang.PreludeLeanDen

@[expose] public section

/-! # Minimum domino rotations for equal row (LeetCode 1007)

Each domino is (top, bottom); turning one swaps its faces. The least number of turns that makes all tops equal or all
bottoms equal, `inl ()` (q's -1) when no turning does. The owner's q program:
`dom:{[t;b] c:(inter/) t,'b; $[0=count c; -1; count[t] - max sum each c[0] =/: (t;b)]}`. -/

rel_module

namespace Rel.Programs.Domino
open Rel Rel.Prog Rel.Prelude

/-- a face value and a count -/
abbrev Num : Obj := Obj.long
/-- the universe the run enumerates a face over (`⊤`, `Λ`); no term below reads it, so no count is bounded by it -/
def Num.U : Num ⟶ Num := range 0 20
/-- a count of turns or of matching faces: an Int64 with no universe, so the run bounds no count -/
abbrev Cnt : Obj := Obj.long
/-- a domino (top, bottom) -/
abbrev Dom : Obj := Num × Num

def zero : Obj.one ⟶ Cnt := {((), 0)}
def one : Obj.one ⟶ Cnt := {((), 1)}
/-- a domino turned over -/
def swap : Dom ⟶ Dom := ⟨π₂, π₁⟩
/-- the faces of a domino -/
def face : Dom ⟶ Num := π₁ ⊔ π₂
/-- a domino left as it is, tagged with no turn: (d, 0) -/
def stay : Dom ⟶ Dom × Cnt := ⟨𝟙, ⊤ ≫ zero⟩
/-- a domino turned over, tagged with one turn: (swap d, 1) -/
def turn : Dom ⟶ Dom × Cnt := ⟨swap, ⊤ ≫ one⟩
/-- rot ≜ 𝟙 ⊔ swap, each choice tagged with its turn count -/
def rot : Dom ⟶ Dom × Cnt := stay ⊔ turn
/-- the least turns that bring v on top of one domino: 0 where its top is v, 1 where only its bottom is, none where
    neither face is v (the least over its choices rot whose top is v) -/
def up : Dom × Num ⟶ Cnt := Λ ((rot × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·)
/-- the least turns that make every top v: each domino's, summed -/
def tops : Dom.L × Num ⟶ Cnt := cpl ≫ L up ≫ sum
/-- the least turns that make every top, or every bottom, one value v, over the faces v of the row -/
def least : Dom.L ⟶ Cnt := Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·)
/-- The specification: the least turns, inl when no value can be made every top or every bottom. -/
def spec : Dom.L ⟶ Obj.one + Cnt := least ≫ inr ⊔ (𝟙 - dom least) ≫ ⊤ ≫ inl

/-- the values a `common` set holds: every value for `inl` (no domino yet) -/
def has : Obj.one + Num.P ⟶ Num := [⊤, elems ≫ ∋]
/-- q's (inter/) t,'b as a plain fold: `inl` before the first domino, then the faces every domino so far has. The
    coproduct seed tells "no domino yet" from an empty intersection; `[⊤, ∈]` reads `inl` as every value. -/
def common : Dom.L ⟶ Obj.one + Num.P := ⦇inl, Λ (π₂ ≫ face ⊓ π₁ ≫ has) ≫ inr⦈

/-- one match: 1 where the face equals v, 0 where it does not (a test on two faces, whose universe the run enumerates) -/
def hit1 : Num × Num ⟶ Cnt := dom (π₁ ⊓ π₂) ≫ ⊤ ≫ one ⊔ (𝟙 - dom (π₁ ⊓ π₂)) ≫ ⊤ ≫ zero
/-- q's sum v =/: f each: the f-faces equal to v, a 0/1 per domino summed at Cnt -/
def count (f : Dom ⟶ Num) : Dom.L × Num ⟶ Cnt := (L f × 𝟙) ≫ cpl ≫ L hit1 ≫ sum
/-- step 3 on the program: the bottoms of the dominoes are the tops of the turned ones -/
theorem countSwap : (L swap × 𝟙) ≫ count π₁ = count π₂ := calc
  (L swap × 𝟙) ≫ count π₁ = ((L swap ≫ L π₁) × (𝟙 ≫ 𝟙)) ≫ cpl ≫ L hit1 ≫ sum := by rel_step [count] (prodComp (L swap) (L π₁) (𝟙 : Num ⟶ Num) 𝟙)
  _ = (L (swap ≫ π₁) × 𝟙) ≫ cpl ≫ L hit1 ≫ sum := by rel_step [] (Core.listRelator.map_comp swap π₁)
  _ = count π₂ := by rel_step [count, swap] (swapFst (A := Num) (B := Num))

/-- q's c[0] -/
def first : Dom.L ⟶ Num := common ≫ inr° ≫ elems ≫ «at» 0
/-- q's count[t] - max sum each c[0] =/: (t;b) -/
def turnsAt : Dom.L × Num ⟶ Cnt := ⟨π₁ ≫ Row.length, Λ (count π₁ ⊔ count π₂) ≫ est (· ≥ ·)⟩ ≫ minus
/-- The program, the owner's q `dom`. -/
def domino : Dom.L ⟶ Obj.one + Cnt := ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ (𝟙 - dom first) ≫ ⊤ ≫ inl

/-- the least turns bringing v on top of one domino: 0 where its top is v, else 1 where its bottom is -/
theorem upEq : up = dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one := calc
  up = Λ (((stay × 𝟙) ⊔ (turn × 𝟙)) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·) := by rel_step [up, rot] (prodSupLeft stay turn (𝟙 : Num ⟶ Num))
  _ = Λ ((stay × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂ ⊔ (turn × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·) := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (stay × 𝟙) (turn × 𝟙) (dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂))
  _ = Λ (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (turn × 𝟙) ≫ dom (π₁ ≫ π₁ ≫ π₁ ⊓ π₂) ≫ π₁ ≫ π₂) ≫ est (· ≤ ·) := by rel_step [stay] (prodPairTopTag (g := (𝟙 : Dom ⟶ Dom)) (e := zero) (by rel_step [] rfl) (domId (A := Dom)) (by rel_step [zero] (litOneSimple (B := Num) 0)) (by rel_step [zero] (litOneEntire (B := Num) 0)) (π₁ : Dom ⟶ Num))
  _ = Λ (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ dom (π₁ ≫ swap ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one) ≫ est (· ≤ ·) := by rel_step [turn] (prodPairTopTag (g := swap) (e := one) (by rel_step [swap] (swapSimple (A := Num) (B := Num))) (by rel_step [swap] (swapEntire (A := Num) (B := Num))) (by rel_step [one] (litOneSimple (B := Num) 1)) (by rel_step [one] (litOneEntire (B := Num) 1)) (π₁ : Dom ⟶ Num))
  _ = Λ (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one) ≫ est (· ≤ ·) := by rel_step [swap] (swapFst (A := Num) (B := Num))
  _ = dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one := by rel_step [zero, one, est] (lamIndicatorEst (X := Dom × Num) (Y := Num) (Z := Num) (π₁ ≫ π₁ ⊓ π₂) (π₁ ≫ π₂ ⊓ π₂))

/-- LeetCode's two examples, two equal dominoes and no domino -/
def x : Obj.long ⟶ Dom.L := {(0, [(2, 5), (1, 2), (2, 6), (4, 2), (2, 3), (2, 2)]),
  (1, [(3, 3), (5, 6), (1, 3), (2, 3), (3, 4)]), (2, [(1, 1), (1, 1)]), (3, [])}
def xSpec : Obj.long ⟶ Obj.one + Cnt := x ≫ spec
def xDomino : Obj.long ⟶ Obj.one + Cnt := x ≫ domino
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
def smallSpec : Obj.long ⟶ Obj.one + Cnt := small ≫ spec
def smallDomino : Obj.long ⟶ Obj.one + Cnt := small ≫ domino
/-- the rows on which no count or sum wraps: fewer than 2^63 dominoes, where `Row.length` has a value -/
def safe : Dom.L ⟶ Dom.L := dom Row.length
/-- 20 and 21 equal dominoes: the program counts 20 matches and has no value at 21 -/
def y : Obj.long ⟶ Dom.L := {(0, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]),
  (1, [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)])}
/-- 30 dominoes, five turned: the program counts past 20 -/
def z : Obj.long ⟶ Dom.L := {(0, [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)])}
def zDomino : Obj.long ⟶ Obj.one + Cnt := z ≫ domino
def zSpec : Obj.long ⟶ Obj.one + Cnt := z ≫ spec
def yDomino : Obj.long ⟶ Obj.one + Cnt := y ≫ domino
def ySpec : Obj.long ⟶ Obj.one + Cnt := y ≫ spec
def ySafe : Obj.long ⟶ Dom.L := y ≫ safe

-- the den simp set closes neither the sum, the folds nor the set rows these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.Domino.swap.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.face.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.Domino.stay.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.turn.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.rot.den`: simp leaves the run term's side with [Rel.Obj.atom, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, flip, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.up.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.tops.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.least.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.spec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.has.den`: simp leaves the run term's side with [Rel.Obj.sum, Rel.Obj.set, CompleteLattice.toLattice, Prop.instCompleteLattice, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.common.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.hit1.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.Domino.count.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.first.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt, Rel.Obj.arr, Singleton.singleton, Rel.Prog.instSingletonProd_rel, Prod.mk, Int64, Int64.instOfNat, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Programs.Domino.turnsAt.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Obj.long, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.domino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Obj.long, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.xDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.smallDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.zDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Obj.long, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.zSpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false, Rel.Obj.long]
---
warning: #rel_compile: no `Rel.Programs.Domino.yDomino.den`: simp leaves the run term's side with [And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.atOn, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
---
warning: #rel_compile: no `Rel.Programs.Domino.ySpec.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, Rel.Lang.estDen, Rel.Lang.ordRelDen, Bool.false]
-/
#guard_msgs in
#rel_compile prog

-- f[2 1 2 4 2 2;5 2 6 2 3 2]=2, f[3 5 1 2 3;3 6 3 3 4]=-1, f[1 1;1 1]=0, on the specification and the program
#guard prog.xSpec.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0), (3, .inl ())]
#guard prog.xDomino.map Tab.toList == .ok [(0, .inr 2), (1, .inl ()), (2, .inr 0), (3, .inl ())]
-- the program against the specification on every small row
-- the count is unbounded: 20 and 21 equal dominoes need no turn, 30 dominoes with five turned need five; safe keeps
-- every row
#guard prog.yDomino.map Tab.toList == .ok [(0, .inr 0), (1, .inr 0)]
#guard prog.ySpec.map Tab.toList == .ok [(0, .inr 0), (1, .inr 0)]
#guard prog.zDomino.map Tab.toList == .ok [(0, .inr 5)]
#guard prog.zSpec.map Tab.toList == .ok [(0, .inr 5)]
#guard (prog.ySafe.map fun t => t.toList.map Prod.fst) == .ok [0, 1]
#guard (do let a ← prog.smallSpec; let b ← prog.smallDomino; pure (a.toList == b.toList && a.toList.length == 80)) == .ok true

/-- v is on a domino where it is its top or its bottom -/
theorem faceTest : dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂) = dom (π₁ ≫ face ⊓ π₂) := calc
  dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂) = dom ((π₁ ≫ π₁ ⊓ π₂) ⊔ (π₁ ≫ π₂ ⊓ π₂)) := by rel_step [] (Core.DistributiveAllegory.dom_sup (C := Core.RelObj) ((π₁ : Dom × Num ⟶ Dom) ≫ π₁ ⊓ π₂) ((π₁ : Dom × Num ⟶ Dom) ≫ π₂ ⊓ π₂))
  _ = dom ((π₁ ≫ π₁ ⊔ π₁ ≫ π₂) ⊓ π₂) := by rel_step [] (inf_sup_right ((π₁ : Dom × Num ⟶ Dom) ≫ π₁) ((π₁ : Dom × Num ⟶ Dom) ≫ π₂) π₂)
  _ = dom (π₁ ≫ face ⊓ π₂) := by rel_step [face] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (π₁ : Dom × Num ⟶ Dom) (π₁ : Dom ⟶ Num) π₂)

/-- the turns bringing v on top of every domino, where v is on each: the row's length less its tops equal to v -/
theorem topsEq : (safe × 𝟙) ≫ tops = dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus := calc
  (safe × 𝟙) ≫ tops = cpl ≫ dom Row.length ≫ L up ≫ sum := by rel_step [tops, safe] (cplLength (A := Dom) (B := Num))
  _ = cpl ≫ dom Row.length ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ zero ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ dom (π₁ ≫ π₂ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one) ≫ sum := by rel_step [] upEq
  _ = cpl ≫ dom (L (dom (π₁ ≫ π₁ ⊓ π₂) ⊔ dom (π₁ ≫ π₂ ⊓ π₂))) ≫ ⟨Row.length, L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ ⊤ ≫ zero) ≫ sum⟩ ≫ minus := by rel_step [zero, one] (countCompl ((π₁ : Dom × Num ⟶ Dom) ≫ π₁ ⊓ π₂) ((π₁ : Dom × Num ⟶ Dom) ≫ π₂ ⊓ π₂))
  _ = cpl ≫ dom (L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨Row.length, L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ ⊤ ≫ zero) ≫ sum⟩ ≫ minus := by rel_step [] faceTest
  _ = dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨cpl ≫ Row.length, cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ ⊤ ≫ zero) ≫ sum⟩ ≫ minus := by rel_step [] (simpleCompDomPair cplSimple (L (dom (π₁ ≫ face ⊓ π₂))) Row.length (L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ ⊤ ≫ zero) ≫ sum))
  _ = dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ ⊤ ≫ zero) ≫ sum⟩ ≫ minus := by rel_step [] (cplLen (A := Dom) (B := Num))
  _ = dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus := by rel_step [count, hit1] (cplMapBranch (outlSimple (A := Num) (B := Num)) (outlEntire (A := Num) (B := Num)) one zero sum)

/-- the same on the turned row: its length less its bottoms equal to v -/
theorem topsSwapEq : (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops = dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus := calc
  (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops = (L swap × 𝟙) ≫ (safe × 𝟙) ≫ tops := by rel_step [safe, swap] (mapDomFstLength (C := Num) (swapSimple (A := Num) (B := Num)) (swapEntire (A := Num) (B := Num)))
  _ = (L swap × 𝟙) ≫ dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus := by rel_step [] topsEq
  _ = dom ((L swap × 𝟙) ≫ cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨(L swap × 𝟙) ≫ π₁ ≫ Row.length, (L swap × 𝟙) ≫ count π₁⟩ ≫ minus := by rel_step [swap] (simpleCompDomPair (prodSimple (S := (𝟙 : Num ⟶ Num)) (Rel.Programs.Aop.mapIsMapSimple (swapSimple (A := Num) (B := Num))) (by rel_step [] rfl)) (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) (π₁ ≫ Row.length) (count π₁))
  _ = dom ((L swap × 𝟙) ≫ cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨(L swap × 𝟙) ≫ π₁ ≫ Row.length, count π₂⟩ ≫ minus := by rel_step [] countSwap
  _ = dom (cpl ≫ L (dom ((swap × 𝟙) ≫ (π₁ ≫ face ⊓ π₂)))) ≫ ⟨(L swap × 𝟙) ≫ π₁ ≫ Row.length, count π₂⟩ ≫ minus := by rel_step [swap] (domMapCplDom (swapSimple (A := Num) (B := Num)) (swapEntire (A := Num) (B := Num)) (π₁ ≫ face ⊓ π₂))
  _ = dom (cpl ≫ L (dom (π₁ ≫ swap ≫ face ⊓ π₂))) ≫ ⟨(L swap × 𝟙) ≫ π₁ ≫ Row.length, count π₂⟩ ≫ minus := by rel_step [swap] (prodFstInfSnd (swapSimple (A := Num) (B := Num)) (swapEntire (A := Num) (B := Num)) face)
  _ = dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨(L swap × 𝟙) ≫ π₁ ≫ Row.length, count π₂⟩ ≫ minus := by rel_step [face, swap] (swapCompSup (A := Num))
  _ = dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus := by rel_step [swap] (mapFstLength (C := Num) (swapEntire (A := Num) (B := Num)))

/-- the counts lie in `[0, 2^63)` -/
theorem countsRange : (count π₁ ⊔ count π₂) ≤ (count π₁ ⊔ count π₂) ≫ range 0 9223372036854775807 := calc
  (count π₁ ⊔ count π₂) ≤ count π₁ ≫ range 0 9223372036854775807 ⊔ count π₂ := by rel_step [count, hit1, one, zero] (countRange (X := Num × Num) (Y := Num) (π₁ ⊓ π₂))
  _ ≤ count π₁ ≫ range 0 9223372036854775807 ⊔ count π₂ ≫ range 0 9223372036854775807 := by rel_step [count, hit1, one, zero] (countRange (X := Num × Num) (Y := Num) (π₁ ⊓ π₂))
  _ = (count π₁ ⊔ count π₂) ≫ range 0 9223372036854775807 := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (count π₁) (count π₂) (range 0 9223372036854775807))

/-- the least turns over the common values v: the length less the most dominoes already showing v -/
theorem leastEq : safe ≫ least = ⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := calc
  safe ≫ least = Λ (safe ≫ ⟨𝟙, ∋ ≫ face⟩ ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by rel_step [least, safe, est] (lamSimpleEst (pair 𝟙 (∋ ≫ face) ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) (· ≤ ·) (domSimple (Row.length (A := Dom))))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (safe × 𝟙) ≫ (tops ⊔ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by rel_step [safe] (pairIdCorefDom (Row.length (A := Dom)) (∋ ≫ face))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ ((safe × 𝟙) ≫ tops ⊔ (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (safe × 𝟙) tops ((L swap × 𝟙) ≫ tops))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus ⊔ (safe × 𝟙) ≫ (L swap × 𝟙) ≫ tops)) ≫ est (· ≤ ·) := by rel_step [] topsEq
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ (dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus ⊔ dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus)) ≫ est (· ≤ ·) := by rel_step [] topsSwapEq
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ (⟨π₁ ≫ Row.length, count π₁⟩ ≫ minus ⊔ ⟨π₁ ≫ Row.length, count π₂⟩ ≫ minus)) ≫ est (· ≤ ·) := by rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂)))) (pair (π₁ ≫ Row.length) (count π₁) ≫ minus) (pair (π₁ ≫ Row.length) (count π₂) ≫ minus))
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ (⟨π₁ ≫ Row.length, count π₁⟩ ⊔ ⟨π₁ ≫ Row.length, count π₂⟩) ≫ minus) ≫ est (· ≤ ·) := by rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (pair (π₁ ≫ Row.length) (count π₁)) (pair (π₁ ≫ Row.length) (count π₂)) minus)
  _ = Λ (⟨𝟙, ∋ ≫ face⟩ ≫ dom (cpl ≫ L (dom (π₁ ≫ face ⊓ π₂))) ≫ ⟨π₁ ≫ Row.length, (count π₁ ⊔ count π₂)⟩ ≫ minus) ≫ est (· ≤ ·) := by rel_step [] (pairSup (π₁ ≫ Row.length) (count π₁) (count π₂))
  _ = Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ ⟨π₁ ≫ Row.length, (count π₁ ⊔ count π₂)⟩ ≫ minus) ≫ est (· ≤ ·) := by rel_step [] (pairIdFoldAll (∋ ≫ face) face)
  _ = Λ (⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, ⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)⟩ ≫ minus) ≫ est (· ≤ ·) := by rel_step [] (pairIdPairFst (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) Row.length (count π₁ ⊔ count π₂))
  _ = ⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by rel_step [est] (lamMinusEst (dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length) (pair 𝟙 (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ (count π₁ ⊔ count π₂)) (simpleComp (domSimple (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)) lengthSimple) (by rel_step [] (lengthRange (A := Dom))) (by rel_step [] countsRange))

/-- the first common value is a face of a domino and of every domino -/
theorem firstLe : first ≤ (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) := calc
  first ≤ common ≫ inr° ≫ elems ≫ ∋ := by rel_step [first] (atZeroMem (A := Num))
  _ = (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) := by rel_step [common, has] (interMem face)

/-- there is a first common value exactly where there is a common value -/
theorem firstDom : dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) = dom first := calc
  dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) = dom (common ≫ inr° ≫ elems ≫ ∋) := by rel_step [common, has] (interMem face)
  _ = dom ((common ≫ inr° ≫ elems) ≫ dom ∋) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (common ≫ inr° ≫ elems) ∋)
  _ = dom ((common ≫ inr° ≫ elems) ≫ dom («at» 0)) := by rel_step [] (domAtMem (A := Num))
  _ = dom first := by rel_step [first, dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (common ≫ inr° ≫ elems) («at» 0))

/-- the first common value is one value -/
theorem firstSimple : first° ≫ first ≤ 𝟙 := calc
  first° ≫ first ≤ 𝟙 := by rel_step [first, common] (simpleComp (foldLSimple inlSimple (simpleComp (lamSimple (π₂ ≫ face ⊓ π₁ ≫ has)) inrSimple)) (simpleComp (le_of_eq (inrInrRecip (A := Obj.one) (B := Num.P))) (simpleComp elemsSimple (atSimple 0))))

/-- `count π₁` is defined wherever the row has a word length -/
theorem countFstDom : dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁) = dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) := calc
  dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁) = dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (cpl ≫ L (dom (π₁ ≫ π₁ ⊓ π₂) ≫ (⊤ : Dom × Num ⟶ Obj.one) ≫ one ⊔ (𝟙 - dom (π₁ ≫ π₁ ⊓ π₂)) ≫ ⊤ ≫ zero) ≫ sum) := by rel_step [count, hit1] (cplMapBranch (outlSimple (A := Num) (B := Num)) (outlEntire (A := Num) (B := Num)) one zero sum)
  _ = dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) := by rel_step [one, zero] (countCplDom (A := Dom) (B := Num) ((π₁ : Dom × Num ⟶ Dom) ≫ π₁ ⊓ π₂))

/-- the turns at the first common value are defined on every row whose length is a word -/
theorem turnsDom : dom (safe ≫ ⟨𝟙, first⟩ ≫ turnsAt) = dom (safe ≫ first) := calc
  dom (safe ≫ ⟨𝟙, first⟩ ≫ turnsAt) = dom (⟨𝟙, first⟩ ≫ (safe × 𝟙) ≫ turnsAt) := by rel_step [safe] (pairIdCorefDom (Row.length (A := Dom)) first)
  _ = dom (⟨𝟙, first⟩ ≫ (safe × 𝟙) ≫ dom turnsAt) := by rel_step [dom, Core.Allegory.dom] (Core.Allegory.dom_comp_dom (C := Core.RelObj) (pair 𝟙 first ≫ (safe × 𝟙)) turnsAt)
  _ = dom (⟨𝟙, first⟩ ≫ (safe × 𝟙) ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁ ⊔ count π₂)) := by rel_step [turnsAt, est] (lamMinusEstDom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) (count π₁ ⊔ count π₂) (by rel_step [] (lengthRange (A := Dom))) countsRange)
  _ = dom (⟨𝟙, first⟩ ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁ ⊔ count π₂)) := by rel_step [safe] (domFst (B := Num) (Row.length (A := Dom)))
  _ = dom (⟨𝟙, first⟩ ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long) ≫ dom (count π₁ ⊔ count π₂)) := by rel_step [] (domIdem (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long))
  _ = dom (⟨𝟙, first⟩ ≫ dom (π₁ ≫ Row.length : Dom.L × Num ⟶ Obj.long)) := by rel_step [] (domCompDomSup (S := count π₂) countFstDom)
  _ = dom (safe ≫ first) := by rel_step [safe] (pairIdDomFst Row.length first)

/-- every common value gives the same turns, so the least over them is the turns at the first -/
theorem leastFirst : safe ≫ least = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt := calc
  safe ≫ least = safe ≫ safe ≫ least := by rel_step [safe] (domIdem (Row.length (A := Dom)))
  _ = safe ≫ ⟨dom (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈) ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by rel_step [] leastEq
  _ = safe ≫ ⟨dom first ≫ Row.length, Λ (⟨𝟙, (∋ ≫ face ⊓ ⦇⊤, π₁ ⊓ π₂ ≫ face⦈)⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by rel_step [] firstDom
  _ = safe ≫ ⟨dom first ≫ Row.length, Λ (⟨𝟙, first⟩ ≫ (count π₁ ⊔ count π₂)) ≫ est (· ≥ ·)⟩ ≫ minus := by rel_step [count, hit1, face, one, zero] (pairIdCover (count π₁ ⊔ count π₂) firstLe firstDom (foldAllCount (∋ ≫ face)))
  _ = safe ≫ ⟨dom first ≫ Row.length, ⟨𝟙, first⟩ ≫ Λ (count π₁ ⊔ count π₂) ≫ est (· ≥ ·)⟩ ≫ minus := by rel_step [est] (lamSimpleEst (count π₁ ⊔ count π₂) (· ≥ ·) (Core.Rel.rpair_simple (R := (𝟙 : Dom.L ⟶ Dom.L)) (by rel_step [] rfl) firstSimple))
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt := by rel_step [turnsAt] (pairIdPairFst first Row.length (Λ (count π₁ ⊔ count π₂) ≫ est (· ≥ ·)))

/-- spec = domino on the rows whose length is a word -/
theorem specDomino : safe ≫ spec = safe ≫ domino := calc
  safe ≫ spec = safe ≫ least ≫ inr ⊔ safe ≫ (𝟙 - dom least) ≫ ⊤ ≫ inl := by rel_step [spec] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) safe (least ≫ (inr : Cnt ⟶ Obj.one + Cnt)) ((𝟙 - dom least) ≫ ⊤ ≫ inl))
  _ = safe ≫ least ≫ inr ⊔ safe ≫ (𝟙 - dom (safe ≫ least)) ≫ ⊤ ≫ inl := by rel_step [safe] (corefComplDom Row.length least)
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ safe ≫ (𝟙 - dom (safe ≫ ⟨𝟙, first⟩ ≫ turnsAt)) ≫ ⊤ ≫ inl := by rel_step [] leastFirst
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ safe ≫ (𝟙 - dom (safe ≫ first)) ≫ ⊤ ≫ inl := by rel_step [] turnsDom
  _ = safe ≫ ⟨𝟙, first⟩ ≫ turnsAt ≫ inr ⊔ safe ≫ (𝟙 - dom first) ≫ ⊤ ≫ inl := by rel_step [safe] (corefComplDom Row.length first)
  _ = safe ≫ domino := by rel_step [domino] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) safe (pair 𝟙 first ≫ turnsAt ≫ (inr : Cnt ⟶ Obj.one + Cnt)) ((𝟙 - dom first) ≫ ⊤ ≫ inl))

end Rel.Programs.Domino
