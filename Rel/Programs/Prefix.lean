import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.AopA7_7_TakeWhile

/-! # `prefix` as a catamorphism

B&dM p.126: `prefix = ⦇nil, nil ∪ cons⦈`, the fold on cons lists whose step, at each element `x` and the prefix
`acc` of the rest, either stops (`nil`) or keeps `x` (`cons`). B&dM's lists are cons lists, so it is the right fold
`⦇…⦈ʳ` here, whose step reads `(x, acc)`. The prelude's `prefix = cat° π₁` is the same relation (`prefixFold`). -/

rel_module

namespace Rel.Programs.prefixCata
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def x : Obj.one ⟶ N.L := {((), [3, 1, 2])}
/-- the empty array -/
def e : Obj.one ⟶ N.L := nil

/-- B&dM p.126 prefix = ⦇nil, nil ∪ cons⦈ -/
def prefixC : N.L ⟶ N.L := ⦇nil, nil ⊔ cons⦈ʳ

/-- B&dM p.126 `⦇nil, nil ∪ cons⦈ = prefix`: `cat° π₁` meets the fold's two equations, so by the fold's universal
property it is the fold (`prefCPrefix`). -/
theorem prefixFold : prefixC = «prefix» := calc
  prefixC = prefC := by rel_step [prefixC, prefC, discNil] rfl
  _ = «prefix» := by rel_step [] (prefCPrefix (A := N))

def xC : Obj.one ⟶ N.L := x ≫ prefixC
def xP : Obj.one ⟶ N.L := x ≫ «prefix»

-- the den simp set leaves `nil` and `prefix` unfolded to their Lean denotations
/--
warning: #rel_compile: no `Rel.Programs.prefixCata.e.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.prefixCata.prefixC.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.prefixCata.xC.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.prefixCata.xP.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.true]
-/
#guard_msgs in
#rel_compile prog

#guard prog.xC.map Tab.toList == .ok [((), []), ((), [3]), ((), [3, 1]), ((), [3, 1, 2])]
#guard prog.xC.map Tab.toList == prog.xP.map Tab.toList

end Rel.Programs.prefixCata
