import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

/-! # Sorting by selection

B&dM §6.6 "Sorting by selection" (diag/aop/06-recursive.typ:286-344): the specification `perm ordered(≤)` and the
derived program `X ≜ ⦇nil, select°⦈°`, on arrays built by snoc, so `select` takes the largest element last;
B&dM's preorder `R`, fixed for the whole of §6.6, is `≤`. -/

rel_module

namespace Rel.Programs.selsort
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def x : Obj.one ⟶ N.L := {((), [3, 1, 2])}
/-- a repeated element -/
def y : Obj.one ⟶ N.L := {((), [2, 1, 2])}
def z : Obj.one ⟶ N.L := {((), [5, 4, 3, 2, 1])}
/-- the empty array -/
def e : Obj.one ⟶ N.L := nil

/-- (xs, a) with every element of xs ≤ a (Lean `ok`, read from the end) -/
def ok : N.L × N ⟶ N.L × N := ⟨π₂, π₁⟩ ≫ cor ((leq (𝟙 : N ⟶ N))° / ∋) ≫ ⟨π₂, π₁⟩
/-- B&dM's `perm snoc° ok`, written as the converse of the insertion it undoes because the converse of `perm` does
not run; the two agree by `perm° = perm` and `ok° = ok`, which no calc here proves yet -/
def select : N.L ⟶ N.L × N := (ok ≫ snoc ≫ perm)°

/-- The converse of a fold needs the arrays it folds: every rearrangement of an input. -/
def C : N.L ⟶ N.L := ran ((x ⊔ y ⊔ z ⊔ e) ≫ perm)
/-- 06:316 `⦇nil, select°⦈°` -/
def X : N.L ⟶ N.L := (C ≫ ⦇nil, select°⦈)°

def xSpec : Obj.one ⟶ N.L := x ≫ perm ≫ ordered (leq 𝟙)
def ySpec : Obj.one ⟶ N.L := y ≫ perm ≫ ordered (leq 𝟙)
def zSpec : Obj.one ⟶ N.L := z ≫ perm ≫ ordered (leq 𝟙)
def eSpec : Obj.one ⟶ N.L := e ≫ perm ≫ ordered (leq 𝟙)
def xX : Obj.one ⟶ N.L := x ≫ X
def yX : Obj.one ⟶ N.L := y ≫ X
def zX : Obj.one ⟶ N.L := z ≫ X
def eX : Obj.one ⟶ N.L := e ≫ X
/-- `C X = C perm ordered(≤)` (selection_sort, 06:316) read on `C`'s arrays: each with its image -/
def graphX : Obj.one ⟶ N.L × N.L := (x ⊔ y ⊔ z ⊔ e) ≫ perm ≫ ⟨𝟙, X⟩
def graphSpec : Obj.one ⟶ N.L × N.L := (x ⊔ y ⊔ z ⊔ e) ≫ perm ≫ ⟨𝟙, perm ≫ ordered (leq 𝟙)⟩

-- the den simp set closes neither the list append nor the left division these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.selsort.e.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.selsort.ok.den`: simp leaves the run term's side with [Rel.Obj.arr, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Programs.selsort.select.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.selsort.C.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.selsort.X.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.selsort.xSpec.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
---
warning: #rel_compile: no `Rel.Programs.selsort.ySpec.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
---
warning: #rel_compile: no `Rel.Programs.selsort.zSpec.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
---
warning: #rel_compile: no `Rel.Programs.selsort.eSpec.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
---
warning: #rel_compile: no `Rel.Programs.selsort.xX.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.selsort.yX.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.selsort.zX.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.selsort.eX.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Programs.selsort.graphX.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Programs.selsort.graphSpec.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
-/
#guard_msgs in
#rel_compile prog

#guard prog.xSpec.map Tab.toList == .ok [((), [1, 2, 3])]
#guard prog.ySpec.map Tab.toList == .ok [((), [1, 2, 2])]
#guard prog.zSpec.map Tab.toList == .ok [((), [1, 2, 3, 4, 5])]
#guard prog.eSpec.map Tab.toList == .ok [((), [])]
#guard prog.xX.map Tab.toList == .ok [((), [1, 2, 3])]
#guard prog.yX.map Tab.toList == .ok [((), [1, 2, 2])]
#guard prog.zX.map Tab.toList == .ok [((), [1, 2, 3, 4, 5])]
#guard prog.eX.map Tab.toList == .ok [((), [])]
#guard prog.graphX.map Tab.toList == prog.graphSpec.map Tab.toList

end Rel.Programs.selsort
