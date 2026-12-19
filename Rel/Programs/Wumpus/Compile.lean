module

public import Rel.Lang.RelCompile
public import Rel.Programs.Wumpus
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Wumpus
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

namespace Rel.Programs.wumpus
open Rel Rel.Prog Rel.Prelude

-- the den simp set closes no left division, no `ran` of a meet and no literal bounded by `≤`: these run unproved
/-- warning: #rel_compile: no `Rel.Programs.wumpus.uniq.den`: simp leaves the run term's side with [Relation.Comp, Prod, Rel.Core.Rel.rpair, Eq, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Programs.wumpus.pit.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.graph, Prod.snd, SDiff.sdiff, Pi.instSDiff, Rel.Obj.prod, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Rel.Core.Rel.rpair, Prod.fst]
---
warning: #rel_compile: no `Rel.Programs.wumpus.wmay.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel, Eq, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.wumpus.wcand.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.wumpus.wumpusCell.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.graph, Prod.snd, Rel.Obj.prod, Rel.Core.Rel.rpair, Prod.fst, Rel.Lang.ldivDen]
---
warning: #rel_compile: no `Rel.Programs.wumpus.noWumpus.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.wumpus.safe.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.wumpus.next.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Programs.wumpus.nx.den`: simp leaves the run term's side with [Rel.Obj.prod, Rel.Core.Rel.graph, Prod.fst, Prod.snd, Rel.Lang.flatDen] -/
#guard_msgs in
#rel_compile prog from Rel.Programs.Wumpus

#guard (prog.nx.map Tab.toList).toOption.any fun l => l.length == 8 && [((0 : Int64), ((1 : Int64), (1 : Int64))),
  (0, (4, 4)), (1, (1, 1)), (2, (1, 1)), (3, (5, 5)), (4, (6, 6)), (4, (9, 9)), (5, (9, 9))].all l.contains
example := frontier.den
example := K.den


end Rel.Programs.wumpus
