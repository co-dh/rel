module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! A value verb in a lifted body (§e), from `Test/Arith`' `arithLifted`: at each key of the two-key
    family `Fm` the fibre of `f⟪Fm⟫` is `f` on the fibre, compared by value as a set. `K = {a,b}`, `J = {i,j}` as
    the codes `0 1`. -/

rel_module

namespace Rel.Lang.Test.arithLifted
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
abbrev J : Obj := Obj.long
def J.U : J ⟶ J := range 0 1
def R₀ : K ⟶ N := {(0, 3), (1, 1)}
def R₁ : K ⟶ N := {(0, 2), (1, 5), (1, 1)}
def Fm : J ⟶ K × N := {(0, (0, 3)), (0, (1, 1)), (1, (0, 2)), (1, (1, 5)), (1, (1, 1))}
def f (S : K ⟶ N) : K ⟶ N := ⟨S, S⟩ ≫ Row.times ⊔ ⟨S ≫ succ N.U, S⟩ ≫ Row.mod
def fF : J ⟶ K × N := f⟪Fm⟫
def f₀ : K ⟶ N := f R₀
def f₁ : K ⟶ N := f R₁

/--
warning: #rel_compile: no `Rel.Lang.Test.arithLifted.f.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.arithLifted.fF.den`: simp leaves the run term's side with [Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.fst, Prod.snd, flip]
---
warning: #rel_compile: no `Rel.Lang.Test.arithLifted.f₀.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.arithLifted.f₁.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.fst, Prod.snd]
-/
#guard_msgs in
#rel_compile prog

#guard (do
  let f : List (Int64 × Int64 × Int64) ← prog.fF.map Tab.toList
  let P0 ← prog.f₀.map Tab.toList
  let P1 ← prog.f₁.map Tab.toList
  let fb (k : Int64) := f.filterMap fun (p : Int64 × Int64 × Int64) => if p.1 == k then some p.2 else none
  pure (!P0.isEmpty && (fb 0).isPerm P0 &&
    !P1.isEmpty && (fb 1).isPerm P1)).toOption == some true
-- `3·3 = 9`, `4 mod 3 = 1`, `1·1 = 1`, `2 mod 1 = 0`
#guard (prog.f₀.map (·.toList.isPerm [(0, 1), (0, 9), (1, 0), (1, 1)])).toOption == some true

end Rel.Lang.Test.arithLifted
