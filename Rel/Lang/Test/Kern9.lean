module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The kernel path, step T9: `kernT9` uses `hylo(c, S)` and the rows `loop`, `merge`, `thinL`.
    `x` holds an empty cell, a cell of one element, and cells with equal elements (so
    `thinL(≤)` keeps both choices: a relation, not a function); `z` is empty (an empty demand).
    `hylo`: `sub` is the depth under `boss` (3 at most; 6 has no root, so no value), `dbl` doubles by the sum functor
    `1 + X` (`succ°` the coalgebra), `ch` has a relation as coalgebra (each node stops or goes up: every depth up
    to its own). A `hylo(c, h)` at `1 + X` is the least fixed point it is, `μX. c [inl, X inr] h` (`hyloL` is the
    list shape only). Each old `test e = literal` is the literal as a definition `eE`, compared by value as a set. -/

rel_module

namespace Rel.Lang.Test.kernT9
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 10
abbrev E : Obj := Obj.long
def E.U : E ⟶ E := range 0 6
def x : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [2, 2]), (5, [4, 4]), (6, [5, 1, 1, 3])}
def xs : N ⟶ N.L := {(1, [1, 2, 3]), (2, []), (3, [1, 2]), (4, [2, 2]), (5, [4, 4]), (6, [1, 1, 3, 5])}
def y : N ⟶ N.L := {(1, [2, 4]), (2, [1, 1]), (3, []), (4, [1, 2, 3]), (5, []), (6, [3, 3])}
def zr : Obj.one ⟶ N := {((), 0)}
def p : N ⟶ (N × N).L := {(1, [(1, 5), (2, 3)]), (2, [(3, 1)]), (3, []), (4, [(2, 2), (2, 2), (5, 0)])}
def q : N ⟶ (N × N).L := {(1, [(1, 7), (2, 9), (2, 0)]), (2, [(3, 1), (3, 1)]), (3, [(4, 4)]), (4, [(2, 2), (5, 0), (5, 0)])}
def boss : E ⟶ E := {(1, 0), (2, 0), (3, 1), (4, 3), (5, 3)}
def rt : E ⟶ Obj.one := {(0, ())}
def ee : E ⟶ Obj.one := {(0, ()), (1, ()), (2, ()), (3, ()), (4, ()), (5, ()), (6, ())}
def lf : E ⟶ E := {(2, 2), (4, 4), (6, 6)}
def z1 : N ⟶ Obj.one := {(0, ())}
def dd : N ⟶ N := {(0, 0), (1, 1), (3, 3), (5, 5)}
def z : N ⟶ N := x ≫ (⊥ : N.L ⟶ N)
def l1 : N ⟶ N := ⟨𝟙, x⟩ ≫ loop plus
def l2 : N ⟶ N := ⟨𝟙, x⟩ ≫ loop (plus ⊔ π₁)
def l3 : N ⟶ N := z ≫ ⟨𝟙, x⟩ ≫ loop plus
def m1 : N ⟶ N.L := ⟨xs, y⟩ ≫ merge (leq N.U)
def m2 : N ⟶ N.L := ⟨x, y⟩ ≫ merge («<» N.U)
def m3 : N ⟶ N.L := z ≫ ⟨x, y⟩ ≫ merge (leq N.U)
def m4 : N ⟶ (N × N).L := ⟨p, q⟩ ≫ merge (π₁ ≫ leq N.U ≫ π₁°)
def m5 : N ⟶ (N × N).L := ⟨q, q⟩ ≫ merge (π₁ ≫ leq N.U ≫ π₁°)
def m6 : N ⟶ (N × N).L := ⟨q, p⟩ ≫ merge (π₁ ≫ «<» N.U ≫ π₁°)
def t1 : N ⟶ N.L := x ≫ thinL (leq N.U)
def t2 : N ⟶ N.L := x ≫ thinL («<» N.U)
def t3 : N ⟶ N.L := z ≫ x ≫ thinL (leq N.U)
def sub : E ⟶ N := Core.Rel.mu fun X => (rt ≫ inl ⊔ boss ≫ inr) ≫ [inl, X ≫ inr] ≫ [zr, succ N.U]
def leaf : E ⟶ N := lf ≫ sub
def ze : E ⟶ E := boss ≫ ⊥
def sube : E ⟶ N := ze ≫ sub
def ch : E ⟶ N := Core.Rel.mu fun X => (ee ≫ inl ⊔ boss ≫ inr) ≫ [inl, X ≫ inr] ≫ [zr, succ N.U]
def dbl : N ⟶ N := dd ≫ Core.Rel.mu fun X => (z1 ≫ inl ⊔ (succ N.U)° ≫ inr) ≫ [inl, X ≫ inr] ≫ [zr, succ N.U ≫ succ N.U]
-- the rows worked by hand from each definition's relations, not read from a run: `l1` `n` plus the sum of `x(n)`, every
-- partial sum in `N = 0…10` (`5`: 13, `6`: 11 are not); `l2` `n` plus the sum of any subsequence of `x(n)`, at most 10;
-- `merge` takes the head of the first array where it is `Q` the other's head, or the other is empty; `thinL` from the
-- right: an element `Q` the chain's head replaces it, one the head is `Q` to is dropped, else pushed; `sub` the depth
-- under `boss`, `6` reaches no root; `ch` `0`, or one more than a value of the boss: every depth up to the node's own
def xE : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [2, 2]), (5, [4, 4]), (6, [5, 1, 1, 3])}
def xsE : N ⟶ N.L := {(1, [1, 2, 3]), (2, []), (3, [1, 2]), (4, [2, 2]), (5, [4, 4]), (6, [1, 1, 3, 5])}
def yE : N ⟶ N.L := {(1, [2, 4]), (2, [1, 1]), (3, []), (4, [1, 2, 3]), (5, []), (6, [3, 3])}
def zrE : Obj.one ⟶ N := {((), 0)}
def l1E : N ⟶ N := {(1, 7), (2, 2), (3, 6), (4, 8)}
def l2E : N ⟶ N := {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 6), (4, 8), (5, 5), (5, 9), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10)}
def m1E : N ⟶ N.L := {(1, [1, 2, 2, 3, 4]), (2, [1, 1]), (3, [1, 2]), (4, [1, 2, 2, 2, 3]), (5, [4, 4]), (6, [1, 1, 3, 3, 3, 5])}
def m2E : N ⟶ N.L := {(1, [2, 3, 1, 2, 4]), (2, [1, 1]), (3, [1, 2]), (4, [1, 2, 2, 2, 3]), (5, [4, 4]), (6, [3, 3, 5, 1, 1, 3])}
def pE : N ⟶ (N × N).L := {(1, [(1, 5), (2, 3)]), (2, [(3, 1)]), (3, []), (4, [(2, 2), (2, 2), (5, 0)])}
def qE : N ⟶ (N × N).L := {(1, [(1, 7), (2, 9), (2, 0)]), (2, [(3, 1), (3, 1)]), (3, [(4, 4)]), (4, [(2, 2), (5, 0), (5, 0)])}
def m4E : N ⟶ (N × N).L := {(1, [(1, 5), (1, 7), (2, 3), (2, 9), (2, 0)]), (2, [(3, 1), (3, 1), (3, 1)]), (3, [(4, 4)]), (4, [(2, 2), (2, 2), (2, 2), (5, 0), (5, 0), (5, 0)])}
def m5E : N ⟶ (N × N).L := {(1, [(1, 7), (1, 7), (2, 9), (2, 0), (2, 9), (2, 0)]), (2, [(3, 1), (3, 1), (3, 1), (3, 1)]), (3, [(4, 4), (4, 4)]), (4, [(2, 2), (2, 2), (5, 0), (5, 0), (5, 0), (5, 0)])}
def m6E : N ⟶ (N × N).L := {(1, [(1, 5), (1, 7), (2, 3), (2, 9), (2, 0)]), (2, [(3, 1), (3, 1), (3, 1)]), (3, [(4, 4)]), (4, [(2, 2), (2, 2), (2, 2), (5, 0), (5, 0), (5, 0)])}
def t1E : N ⟶ N.L := {(1, [1]), (2, []), (3, [1]), (4, [2]), (5, [4]), (6, [1])}
def t2E : N ⟶ N.L := {(1, [1]), (2, []), (3, [1]), (4, [2, 2]), (5, [4, 4]), (6, [1, 1])}
def bossE : E ⟶ E := {(1, 0), (2, 0), (3, 1), (4, 3), (5, 3)}
def rtE : E ⟶ Obj.one := {(0, ())}
def eeE : E ⟶ Obj.one := {(0, ()), (1, ()), (2, ()), (3, ()), (4, ()), (5, ()), (6, ())}
def subE : E ⟶ N := {(0, 0), (1, 1), (2, 1), (3, 2), (4, 3), (5, 3)}
def lfE : E ⟶ E := {(2, 2), (4, 4), (6, 6)}
def leafE : E ⟶ N := {(2, 1), (4, 3)}
def chE : E ⟶ N := {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (6, 0)}
def z1E : N ⟶ Obj.one := {(0, ())}
def ddE : N ⟶ N := {(0, 0), (1, 1), (3, 3), (5, 5)}
def dblE : N ⟶ N := {(0, 0), (1, 2), (3, 6), (5, 10)}

/--
warning: #rel_compile: no `Rel.Lang.Test.kernT9.l1.den`: simp leaves the run term's side with [Rel.Lang.loopDen, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.l2.den`: simp leaves the run term's side with [Rel.Lang.loopDen, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.l3.den`: simp leaves the run term's side with [Rel.Lang.loopDen, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.m1.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.m2.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.m3.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.m4.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.m5.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.m6.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.t1.den`: simp leaves the run term's side with [Rel.Rep.thinLDen, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.t2.den`: simp leaves the run term's side with [Rel.Rep.thinLDen, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT9.t3.den`: simp leaves the run term's side with [Rel.Rep.thinLDen, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.x.map Tab.toList).isPerm (← prog.xE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.xs.map Tab.toList).isPerm (← prog.xsE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.y.map Tab.toList).isPerm (← prog.yE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.zr.map Tab.toList).isPerm (← prog.zrE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.l1.map Tab.toList).isPerm (← prog.l1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.l2.map Tab.toList).isPerm (← prog.l2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.m1.map Tab.toList).isPerm (← prog.m1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.m2.map Tab.toList).isPerm (← prog.m2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.p.map Tab.toList).isPerm (← prog.pE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.q.map Tab.toList).isPerm (← prog.qE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.m4.map Tab.toList).isPerm (← prog.m4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.m5.map Tab.toList).isPerm (← prog.m5E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.m6.map Tab.toList).isPerm (← prog.m6E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.t1.map Tab.toList).isPerm (← prog.t1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.t2.map Tab.toList).isPerm (← prog.t2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.boss.map Tab.toList).isPerm (← prog.bossE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.rt.map Tab.toList).isPerm (← prog.rtE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.ee.map Tab.toList).isPerm (← prog.eeE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.sub.map Tab.toList).isPerm (← prog.subE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.lf.map Tab.toList).isPerm (← prog.lfE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.leaf.map Tab.toList).isPerm (← prog.leafE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.ch.map Tab.toList).isPerm (← prog.chE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.z1.map Tab.toList).isPerm (← prog.z1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.dd.map Tab.toList).isPerm (← prog.ddE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.dbl.map Tab.toList).isPerm (← prog.dblE.map Tab.toList))).toOption == some true
#guard (prog.z.map Tab.toList).toOption == some []
#guard (prog.l3.map Tab.toList).toOption == some []
#guard (prog.m3.map Tab.toList).toOption == some []
#guard (prog.t3.map Tab.toList).toOption == some []
#guard (prog.ze.map Tab.toList).toOption == some []
#guard (prog.sube.map Tab.toList).toOption == some []

-- not vacuous: the kernel tables have rows where the input does, none on the empty demand
#guard [prog.l1, prog.l2, prog.dbl, prog.sub, prog.leaf, prog.ch].all fun d => (d.map (·.n.toNat != 0)).toOption == some true
#guard [prog.m1, prog.m2, prog.t1, prog.t2].all fun d => (d.map (·.n.toNat != 0)).toOption == some true
-- `merge` with ties under a preorder (`π₁ ≤ π₁°`: equal first, different second) and duplicates in both inputs: one
-- merged list per key (`List.merge`), each round's state carrying one copy of `x`'s payload (`Tab.pack`)
#guard [prog.m4, prog.m5, prog.m6].all fun d => (d.map (·.n.toNat)).toOption == some 4
#guard [prog.l3, prog.sube].all fun d => (d.map (·.n.toNat)).toOption == some 0
#guard [prog.m3, prog.t3].all fun d => (d.map (·.n.toNat)).toOption == some 0

end Rel.Lang.Test.kernT9
