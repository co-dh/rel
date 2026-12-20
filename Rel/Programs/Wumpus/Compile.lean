module public import Rel.Lang.RelCompile
public import Rel.Programs.Wumpus
 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Wumpus  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

namespace Rel.Programs.wumpus
open Rel Rel.Prog Rel.Prelude

-- the den simp set closes no left division, no `ran` of a meet and no literal bounded by `≤`: these run unproved
/--
error: #rel_compile: no `Rel.Programs.wumpus.nx.den`: #rel_compile reify: `Rel.Programs.wumpus.nx`: no row law's right side is it: ρ
  0 C C
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Wumpus

#guard (prog.nx.map Tab.toList).toOption.any fun l => l.length == 8 && [((0 : Int64), ((1 : Int64), (1 : Int64))),
  (0, (4, 4)), (1, (1, 1)), (2, (1, 1)), (3, (5, 5)), (4, (6, 6)), (4, (9, 9)), (5, (9, 9))].all l.contains
example := frontier.den
example := K.den


end Rel.Programs.wumpus
