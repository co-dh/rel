module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! FIXF-12d: the type functor `T(s) = ⦇L(s, 𝟙) α⦈` on `μ(1 + (A×X))`, a list since LISTFIX (`α = [nil, cons]`):
    the right fold `⦇nil, (s × 𝟙) ≫ cons⦈ʳ` maps the payload of `2 :: nil` to `3 :: nil`. The `fix` rows (`ℕ` as
    `μ(1+X)`, binary trees) are in `Test/FixObj` and `Test/FixTree`. -/

namespace Rel.Lang.TestFixCata
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
def s : N ⟶ N := {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 0)}
def t1 : Obj.one ⟶ N.L := {((), [2])}
def t3 : Obj.one ⟶ N.L := {((), [3])}
def inc : N.L ⟶ N.L := ⦇nil, (s × 𝟙) ≫ cons⦈ʳ
def y : Obj.one ⟶ N.L := t1 ≫ inc

/--
warning: #rel_compile: no `Rel.Lang.TestFixCata.inc.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Core.Rel.rpair]
---
warning: #rel_compile: no `Rel.Lang.TestFixCata.y.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Core.Rel.rpair]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.y.map Tab.toList) == (← prog.t3.map Tab.toList))).toOption == some true
#guard (prog.y.map Tab.toList).toOption == some [((), [3])]

end Rel.Lang.TestFixCata
