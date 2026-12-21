module public import Rel.Lang.RelCompile
public import Rel.Programs.Wumpus
 public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Wumpus  public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

namespace Rel.Programs.wumpus
open Rel Rel.Prog Rel.Prelude

-- the den simp set closes no left division, no `ran` of a meet and no literal bounded by `≤`: these run unproved
/--
error: #rel_compile: no `Rel.Programs.wumpus.nx.den`: #rel_compile reify: `Rel.Programs.wumpus.nx`: its body (((Lang.Tm.prim
              Lang.ranRow).arg
          ((Lang.Tm.var 0).comp (Lang.Tm.call [] `Rel.Programs.wumpus.adj none [] prog.adj.s))).comp
      (Lang.Tm.id.diff (Lang.Tm.var 0))).meet
  (((Lang.Tm.var 0).join
        ((Lang.Tm.prim Lang.ranRow).arg
          (((Lang.Tm.var 0).comp (Lang.Tm.id.diff (Lang.Tm.var 1))).comp
            (Lang.Tm.call [] `Rel.Programs.wumpus.adj none [] prog.adj.s)))).meet
    (Lang.Tm.id.diff
      ((Lang.Tm.prim Lang.ranRow).arg
        ((((Lang.Tm.var 2).comp Lang.Tm.id.top).ldiv (Lang.Tm.call [] `Rel.Programs.wumpus.adj none [] prog.adj.s)
              Lang.Tm.id Lang.Tm.id).comp
          (Lang.Tm.id.diff
            ((Lang.Tm.var 0).join
              ((Lang.Tm.prim Lang.ranRow).arg
                (((Lang.Tm.var 0).comp (Lang.Tm.id.diff (Lang.Tm.var 2))).comp
                  (Lang.Tm.call [] `Rel.Programs.wumpus.adj none []
                    prog.adj.s))))))))) has a node with no lift to a family (`Tm.lift`): fam fun i =>
  next (fib V i) (fib B i) (fib S i)
-/
#guard_msgs in
#rel_compile prog from Rel.Programs.Wumpus

#guard (prog.nx.map Tab.toList).toOption.any fun l => l.length == 8 && [((0 : Int64), ((1 : Int64), (1 : Int64))),
  (0, (4, 4)), (1, (1, 1)), (2, (1, 1)), (3, (5, 5)), (4, (6, 6)), (4, (9, 9)), (5, (9, 9))].all l.contains
example := frontier.den
example := K.den


end Rel.Programs.wumpus
