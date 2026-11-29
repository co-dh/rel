module

public import Rel.Run.Fix
public import Rel.Run.Alpha

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The level loop of `⦇h⦈` at a `fix F` (architecture §8.7.1): the nodes of the trees in demand, one round per depth
from the deepest up, each round one pass of `Tab` operators on the nodes of that level (`step`). The round count is the
tree's depth plus one; no round reads `p` or joins the nodes with themselves. -/

namespace Rel

/-- **The rounds of a tree fold**, `n` levels: the values `V` of the nodes of the levels below `n`, then round `n - 1`
(`step`, given its level) adds those of level `n - 1`; the rounds go deepest first, so the root's level runs last. `V` has
its payload cut (`Tab.pack`) after each round, as `foldRounds`'s `P`. -/
def Tab.cataRounds {K V : Obj} (step : Nat → Tab K V → Except String (Tab K V)) : Nat → Tab K V →
    Except String (Tab K V)
  | 0, V => pure V
  | n + 1, V => do Tab.cataRounds step n (← (← step n V).pack)

end Rel
