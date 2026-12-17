module

public import Rel.Run.Canon
public import Rel.Run.Cols

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! Whether a frame's keys are its positions `0 … n-1` row by row, checked by kernels: no `Known` field carries it
(architecture §0). `GenK.filterBy` reads it. -/

namespace Rel
open Rel.Kernel

namespace Tab

/-- Whether the `n` keys of `x` are the positions `0 … n-1`, row by row: `colMap .ne` against the positions
(`.pos`, as `shiftCol` reads them), then its `or` (`colTotal`) is `0`. -/
def keysArePos {B : Obj} (x : Tab .long B) : Except String Bool := do
  let d ← colMap .ne x.n (Arr.enc (t := .i64) x.key) .pos
  pure ((← colTotal .or x.n d) == 0)

end Tab

end Rel
