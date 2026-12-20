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
def f (S : K ⟶ N) : K ⟶ N.L.L := K.U ≫ (⟨S, Λ S ≫ elems⟩ ≫ cons ≫ inits ⊔ Λ S ≫ elems ≫ cat° ≫ π₁ ≫ tails)
def fF : J ⟶ K × N.L.L := f⟪Fm⟫
def f₀ : K ⟶ N.L.L := f R₀
def f₁ : K ⟶ N.L.L := f R₁

/--
error: #rel_compile: no `Rel.Lang.Test.listsLifted.fF.den`: #rel_compile reify: `Rel.Lang.Test.listsLifted.fF`: no row law's right side is it: ρ
  0 K N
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
