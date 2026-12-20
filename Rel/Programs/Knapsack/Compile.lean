module 
public import Rel.Programs.Knapsack
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Knapsack public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

namespace Rel.Programs.knapsack
open Rel Rel.Prog Rel.Prelude

-- the den simp set closes neither the sum, the list append nor the loop these rows unfold to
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
