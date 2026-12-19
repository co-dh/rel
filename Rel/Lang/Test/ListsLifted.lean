module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! A list row in a lifted body (§e), from `Test/Lists`' `listsLifted`: at each key of the two-key family
    `Fm` the fibre of `f⟪Fm⟫` is `f` on the fibre, compared by value as a set. `K = {a,b}`, `J = {i,j}` as the codes
    `0 1`. -/

rel_module

namespace Rel.Lang.Test.listsLifted
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
abbrev J : Obj := Obj.long
def J.U : J ⟶ J := range 0 1
def R₀ : K ⟶ N := {(0, 3), (0, 1)}
def R₁ : K ⟶ N := {(0, 2), (1, 5), (1, 1)}
def Fm : J ⟶ K × N := {(0, (0, 3)), (0, (0, 1)), (1, (0, 2)), (1, (1, 5)), (1, (1, 1))}
def f (S : K ⟶ N) : K ⟶ N.L.L := ⟨S, Λ S ≫ elems⟩ ≫ cons ≫ inits ⊔ Λ S ≫ elems ≫ cat° ≫ π₁ ≫ tails
def fF : J ⟶ K × N.L.L := f⟪Fm⟫
def f₀ : K ⟶ N.L.L := f R₀
def f₁ : K ⟶ N.L.L := f R₁

/--
warning: #rel_compile: no `Rel.Lang.Test.listsLifted.f.den`: simp leaves the run term's side with [List.map, Nat, List.take, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.drop]
---
warning: #rel_compile: no `Rel.Lang.Test.listsLifted.fF.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.flatDen, List.map, Nat, List.take, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.drop]
---
warning: #rel_compile: no `Rel.Lang.Test.listsLifted.f₀.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, List.map, Nat, List.take, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.drop]
---
warning: #rel_compile: no `Rel.Lang.Test.listsLifted.f₁.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, List.map, Nat, List.take, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.drop]
-/
#guard_msgs in
#rel_compile prog

#guard (do
  let f : List (Int64 × Int64 × List (List Int64)) ← prog.fF.map Tab.toList
  let P0 ← prog.f₀.map Tab.toList
  let P1 ← prog.f₁.map Tab.toList
  let fb (k : Int64) := f.filterMap fun (p : Int64 × Int64 × List (List Int64)) => if p.1 == k then some p.2 else none
  pure (!P0.isEmpty && (fb 0).isPerm P0 &&
    !P1.isEmpty && (fb 1).isPerm P1)).toOption == some true

end Rel.Lang.Test.listsLifted
