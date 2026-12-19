module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public import Rel.Lang.Laws.AopA7_7_TakeWhile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.Laws.AopA7_7_TakeWhile

@[expose] public section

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

/-- B&dM p.126 `prefix = ⦇nil, nil ∪ cons⦈`: `cat° π₁` meets the fold's two equations (`prefixNil`, `prefixCons`), so by the fold's
universal property `foldrUP` it is the fold (`prefixPrefC`). -/
theorem prefixFold : «prefix» = prefixC := calc
  «prefix» = prefC := by rel_step [] (prefixPrefC (A := N))
  _ = prefixC := by rel_step [prefixC, prefC, discNil] rfl

def xC : Obj.one ⟶ N.L := x ≫ prefixC

-- the den simp set leaves `nil` and `prefix` unfolded to their Lean denotations
set_option rel_compile.src true
/--
warning: #rel_compile: no `Rel.Programs.prefixCata.e.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.prefixCata.prefixC.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Programs.prefixCata.xC.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
-/
#guard_msgs in
#rel_compile prog

#guard prog.xC.map Tab.toList == .ok [((), []), ((), [3]), ((), [3, 1]), ((), [3, 1, 2])]

end Rel.Programs.prefixCata
