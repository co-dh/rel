module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The Party fold `μX : ⟨𝟙, kids L(X)⟩ S` (the ratings of a subtree summed) on Party-shaped data: a tree, a chain,
    a single node, no node; and B&dM's quicksort (p.154–156) as the least fixed point of its hylomorphism
    `μX : c (𝟙 + ((X×𝟙)×X)) [nil, join]`, read on a universe of `[M]` built from `M.U` alone (every list of at most
    three elements of `M = 0…3`). `E = {a,b,c,d,e,f,g,h,i,m}` as the codes `0 … 9`. Expected rows worked by
    hand. Not ported: `total = hylo(⟨𝟙, kids⟩, S)` and its `test total = totalμ` (a rel_module has no `hylo` of the
    functor `E × L(X)`, only `hyloL` of the list functor: a tree datatype, owner J: last); `hyloCycle` (the old run's
    error text for a cyclic coalgebra, a `rel_program` front-end message). -/

namespace Rel.Lang.TestHylo
open Rel Rel.Prog Rel.Prelude

abbrev E : Obj := Obj.long
def E.U : E ⟶ E := range 0 9
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
-- a tree under a (0), a chain g h i (6 7 8), one employee m (9)
def boss : E ⟶ E := {(1, 0), (2, 0), (3, 1), (4, 1), (5, 2), (7, 6), (8, 7)}
def rating : E ⟶ N := {(0, 3), (1, 7), (2, 2), (3, 5), (4, 1), (5, 8), (6, 4), (7, 5), (8, 4), (9, 0)}
def kids : E ⟶ E.L := Λ boss° ≫ elems
def S : E × N.L ⟶ N := ⟨π₁ ≫ rating, π₂ ≫ sum⟩ ≫ plus
def totalμ : E ⟶ N := Core.Rel.mu fun X => ⟨𝟙, kids ≫ L X⟩ ≫ S
def ta : E ⟶ N := {(0, 0)} ≫ totalμ
def tg : E ⟶ N := {(6, 6)} ≫ totalμ
def tm : E ⟶ N := {(9, 9)} ≫ totalμ
def t0 : E ⟶ N := (⊥ : E ⟶ E) ≫ totalμ

abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 3
def x : Obj.one ⟶ M.L := {((), [3, 1, 2])}
def y : Obj.one ⟶ M.L := {((), [2, 1, 2])}
def e : Obj.one ⟶ M.L := nil
def join : (M.L × M) × M.L ⟶ M.L := (snoc × 𝟙) ≫ cat
-- the pivot at least every element before it and at most every one after it
def check' : (M.L × M) × M.L ⟶ (M.L × M) × M.L :=
  dom (π₁ ≫ ⟨π₂, π₁⟩ ≫ cor ((leq M.U)° / ∋)) ⊓ dom (⟨π₁ ≫ π₂, π₂⟩ ≫ cor (leq M.U / ∋))
def split : M.L ⟶ (M.L × M) × M.L := perm ≫ cat° ≫ (snoc° × 𝟙) ≫ check'
def c : M.L ⟶ Obj.one + ((M.L × M) × M.L) := ran (nil : Obj.one ⟶ M.L) ≫ (⊤ : M.L ⟶ Obj.one) ≫ inl ⊔ split ≫ inr
/-- one element of `M` more at the end of each list of `g`, or none -/
def grow (g : Obj.one ⟶ M.L) : Obj.one ⟶ M.L := g ⊔ pair g (⊤ : Obj.one ⟶ M) ≫ snoc
/-- a universe of `[M]` from `M.U` alone: every list of at most three elements of `M` -/
def L3 : M.L ⟶ M.L := ran (grow (grow (grow nil)))
/-- the book's `μX : c (𝟙 + ((X×𝟙)×X)) [nil, join]` read on the universe `U` of `[M]`: `split` only shortens a list,
    so on a universe closed under sublists this is the whole-type `μ` cut to `U` -/
def sort (U : M.L ⟶ M.L) : M.L ⟶ M.L := Core.Rel.mu fun X => U ≫ c ≫ junc nil (((X × 𝟙) × X) ≫ join)
def xs : Obj.one ⟶ M.L := x ≫ sort L3
def ys : Obj.one ⟶ M.L := y ≫ sort L3
def es : Obj.one ⟶ M.L := e ≫ sort L3

/--
warning: #rel_compile: no `Rel.Lang.TestHylo.kids.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.S.den`: simp leaves the run term's side with [Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.totalμ.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.ta.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.tg.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.tm.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.t0.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.e.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.join.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.check'.den`: simp leaves the run term's side with [Rel.Obj.arr, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.split.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.c.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.grow.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.L3.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.sort.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.xs.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.ys.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.TestHylo.es.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
-/
#guard_msgs in
#rel_compile prog

-- by hand: a's subtree a b c d e f rates 3+7+2+5+1+8 = 26; g h i 4+5+4 = 13; m 0; no node, no row
#guard (prog.ta.map (·.toList.isPerm [(0, 26)])).toOption == some true
#guard (prog.tg.map (·.toList.isPerm [(6, 13)])).toOption == some true
#guard (prog.tm.map (·.toList.isPerm [(9, 0)])).toOption == some true
#guard (prog.t0.map (·.toList.isPerm [])).toOption == some true
#guard (prog.xs.map (·.toList.isPerm [((), [1, 2, 3])])).toOption == some true
#guard (prog.ys.map (·.toList.isPerm [((), [1, 2, 2])])).toOption == some true
#guard (prog.es.map (·.toList.isPerm [((), [])])).toOption == some true

end Rel.Lang.TestHylo