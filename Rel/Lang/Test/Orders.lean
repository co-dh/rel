module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! `<` at objects no atom of `cmpRow`'s `num` stores (O2): the prelude's `lt`, lexicographic at a pair
    (`Obj.lt_prod`), never the row. The old file's `test e₁ = e₂` rows on these fixtures are `#guard`s comparing
    both sides (`doc/rel-lean-subset.zh.typ`, `test e = f` → `#guard`).
    Not ported: `≤` at a pair and `<`, `≤` at `1+N` (the rel_module prelude defines `lt` at pairs only, no `le`
    and no order at a sum); the rows at `[C]×[C]` (arch §4 row 9: `[char]` has no universe); the two `errAt` rows,
    which read the `rel_program` text front end. -/

namespace Rel.Lang.Test.Orders
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 4
def p : N ⟶ (N × N) × (N × N) := {(0, ((0, 1), (1, 0))), (1, ((1, 0), (0, 1))), (2, ((1, 1), (1, 1)))}
def pLt : N ⟶ N := dom (p ≫ cor (· < ·))
def pGt : N ⟶ N := dom (p ≫ pair π₂ π₁ ≫ cor (· < ·))
def pEq : N ⟶ N := dom (p ≫ dom (π₁ ⊓ π₂))
def pLtEq : N ⟶ (N × N) × (N × N) := p ≫ cor (· < ·) ⊔ p ≫ dom (π₁ ⊓ π₂)

/-- `<` and its converse at `Q×Q`, given its universe: `(0,2) < (1,0)` (first component first). -/
abbrev Q : Obj := Obj.long
def Q.U : Q ⟶ Q := range 0 2
def lo : Q ⟶ Q × Q := {(0, (0, 2))}
def hi : Q ⟶ Q × Q := {(0, (1, 0))}
def c1 : Q ⟶ Q × Q := lo ≫ «<» (Q.U × Q.U) ⊓ hi
def c2 : Q ⟶ Q × Q := hi ≫ «<» (Q.U × Q.U) ⊓ lo
def c4 : Q ⟶ Q × Q := hi ≫ («<» (Q.U × Q.U))° ⊓ lo

/-- `asc(P)` at an object that is no atom runs its prelude text `(dom(P) Λ(> dom(P)) length)°`: number `j` is the
    `j`-th smallest pair of `dom P` in `Obj.lt` order. -/
def P : Q × Q ⟶ Q × Q := {((1, 0), (1, 0)), ((0, 2), (0, 2))}
def a : Obj.long ⟶ Q × Q := asc (𝟙 : Obj.long ⟶ Obj.long) P

/--
warning: #rel_compile: no `Rel.Lang.Test.Orders.pLt.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, Int, Int.instLEInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.Test.Orders.pGt.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, Int, Int.instLEInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.Test.Orders.pLtEq.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, Int, Int.instLEInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Lang.ordRelDen, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.Test.Orders.c1.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Eq, flip, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Max.max, Pi.instMaxForall_mathlib, SemilatticeSup.toMax, Lattice.toSemilatticeSup, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Orders.c2.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Eq, flip, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Max.max, Pi.instMaxForall_mathlib, SemilatticeSup.toMax, Lattice.toSemilatticeSup, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Orders.c4.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, Prod.snd, Max.max, Pi.instMaxForall_mathlib, SemilatticeSup.toMax, Lattice.toSemilatticeSup, Eq, Prod.fst, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Lang.Test.Orders.a.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.pLt.map Tab.toList).toOption == some [(0, 0)]
#guard (prog.pGt.map Tab.toList).toOption == some [(1, 1)]
#guard (prog.pEq.map Tab.toList).toOption == some [(2, 2)]
#guard (do pure ((← prog.pLtEq.map Tab.toList).isPerm [(0, ((0, 1), (1, 0))), (2, ((1, 1), (1, 1)))])).toOption == some true
#guard (prog.c1.map Tab.toList).toOption == some [(0, (1, 0))]
#guard (prog.c2.map Tab.toList).toOption == some []
#guard (prog.c4.map Tab.toList).toOption == some [(0, (0, 2))]
#guard (prog.a.map Tab.toList).toOption == some [(0, (0, 2)), (1, (1, 0))]

end Rel.Lang.Test.Orders
