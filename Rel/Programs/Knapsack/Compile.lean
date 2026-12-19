module

public import Rel.Lang.RelCompile
public import Rel.Programs.Knapsack
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Knapsack
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

namespace Rel.Programs.knapsack
open Rel Rel.Prog Rel.Prelude

-- the den simp set closes neither the sum, the list append nor the loop these rows unfold to
/--
warning: #rel_compile: no `Rel.Programs.knapsack.X.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.value.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.weight.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.within.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Obj.prod, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.R.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.Q.den`: simp leaves the run term's side with [Rel.Obj.arr, Rel.Obj.prod, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.s.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.S.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.p.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.h₁.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, List.filter, Decidable.decide, Rel.Lang.inDom, Rel.Lang.sumAt, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Programs.knapsack.step.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, List.filter, Decidable.decide, Rel.Lang.inDom, Rel.Lang.sumAt, Classical.propDecidable, List.merge, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl, Rel.Rep.thinLDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.kept.den`: simp leaves the run term's side with [List.nil, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.filter, Decidable.decide, Rel.Lang.inDom, Rel.Lang.sumAt, Classical.propDecidable, List.merge, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl, Rel.Rep.thinLDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.knap.den`: simp leaves the run term's side with [List.nil, Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.filter, Decidable.decide, Rel.Lang.inDom, Rel.Lang.sumAt, Classical.propDecidable, List.merge, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl, Rel.Rep.thinLDen, Rel.Lang.estDen]
---
warning: #rel_compile: no `Rel.Programs.knapsack.specFold.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Programs.knapsack.specSeq.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil, Rel.Lang.sumAt]
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Knapsack

-- (8.4.1a) step 1, cata-fusion on the invariant packings: `Rel.Programs.Aop.knapSpec` (A8_4_Knapsack.lean)
#guard prog.specFold.map Tab.toList == prog.specSeq.map Tab.toList
-- (8.4.1a) steps 2-3, Theorem 8.2 with the body split (8.4.2a): `Rel.Programs.Aop.knapLaws` (A8_4_Knapsack.lean)
#guard prog.p.map Tab.toList == prog.s.map Tab.toList
#guard (do let a ← prog.knap; let b ← prog.s; pure (a.toList.all b.toList.contains)) == .ok true
#guard prog.s.map Tab.toList == .ok [(K.a, [(5, 4), (6, 5)]), (K.b, [(2, 2), (9, 8)]), (K.c, [(1, 9)]),
  (K.d, [(5, 4), (5, 5)]), (K.d, [(5, 4), (5, 6)])]
-- run_kept (companion p.96, 08-thinning.typ:754): a's fold keeps seven packings, none both less valuable and heavier
#guard (do let a ← prog.kept; pure (a.toList == [(K.a, [[(5, 4), (6, 5)], [(3, 3), (6, 5)], [(3, 3), (5, 4)], [(6, 5)], [(5, 4)],
  [(3, 3)], []]), (K.b, [[(2, 2), (9, 8)], [(2, 2), (7, 4)], [(7, 4)], [(2, 2)], []]), (K.c, [[(1, 9)], []]),
  (K.d, [[(5, 4), (5, 5)], [(5, 4)], []])])) == .ok true
-- run_knap (08-thinning.typ:750): a's one best packing (6,5),(5,4), value 11, weight 9
#guard prog.knap.map Tab.toList == .ok [(K.a, [(5, 4), (6, 5)]), (K.b, [(2, 2), (9, 8)]), (K.c, [(1, 9)]),
  (K.d, [(5, 4), (5, 5)])]


end Rel.Programs.knapsack
