module

public import Rel.Run.Canon
public import Rel.Run.Cols

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `distinct(x) = firstOcc(x) ≫ x` (`Rel.Programs.frameGroup`) on a frame column whose values are already in runs:
the first row of each run (`kseen` on the values, no `kasc`) is the first position of its value, so the answer is
the values gathered there, numbered `0 … k-1`. Only where the keys are the positions `0 … n-1` row by row (a
frame), checked by kernels: no `Known` field carries it (architecture §0). -/

namespace Rel
open Rel.Kernel

namespace Tab

/-- Whether the `n` keys of `x` are the positions `0 … n-1`, row by row: `colMap .ne` against the positions
(`.pos`, as `shiftCol` reads them), then its `or` (`colTotal`) is `0`. -/
def keysArePos {B : Obj} (x : Tab .long B) : Except String Bool := do
  let d ← colMap .ne x.n (Arr.enc (t := .i64) x.key) .pos
  pure ((← colTotal .or x.n d) == 0)

/-- **`distinct(x)` on runs**: where the keys are the positions (`keysArePos`) and `kseen` answers on the values
(they are in runs), position `j` to the value at the `j`-th first row `f[j]` (`kgather`); `none` elsewhere. -/
def distinctRuns {B : Obj} (x : Tab .long B) : Except String (Option (Tab .long B)) := do
  if 2 ^ 63 ≤ x.n.toNat then return none
  if !(← x.keysArePos) then return none
  match kseen x.n (← ValsB.cols x.val) with
  | .error _ => return none
  | .ok (k, _, f) => return some ⟨k.toUSize, ← Arr.pos k.toUSize, ← ValsB.gather k.toUSize f x.val⟩

end Tab

end Rel
