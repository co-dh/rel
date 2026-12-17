module

public import Rel.Run.Canon
public import Rel.Run.Cols
public import Rel.Run.Div
public import Rel.Run.Power
public import Rel.Run.Asc
public import Rel.Run.Comp

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `distinct(x) = firstOcc(x) x` (`Rel.Programs.frameGroup`, `firstOcc(c) = dom(c) asc(ran(agg(c°, at(0))))`) on a
column `x : ℕ ⟶ B`. Where `x` is a frame column whose values are already in runs, the first row of each run (`kseen`
on the values, no `kasc`) is the first position of its value, so the answer is the values gathered there, numbered
`0 … k-1` (`distinctRuns`). That needs the keys to be the positions `0 … n-1` row by row, which no `Known` field
carries (architecture §0), so kernels check it (`keysArePos`); elsewhere the definition's text runs (`distinctText`).
`GenK.filterBy` reads `keysArePos` too. -/

namespace Rel
open Rel.Kernel

namespace Tab

/-- Whether the `n` keys of `x` are the positions `0 … n-1`, row by row: `colMap .ne` against the positions
(`.pos`, as `shiftCol` reads them), then the count of unequal rows (`colPrefixN .add`) is `0`. -/
def keysArePos {B : Obj} (x : Tab .long B) : Except String Bool := do
  let d ← colMap .ne x.n (Arr.enc (t := .i64) x.key) .pos
  pure ((← colPrefixN .add x.n d).2 == 0)

/-- **`distinct(x)` on runs**: where the keys are the positions (`keysArePos`) and `kseen` answers on the values
(they are in runs), position `j` to the value at the `j`-th first row `f[j]` (`kgather`); `none` elsewhere. -/
def distinctRuns {B : Obj} (x : Tab .long B) : Except String (Option (Tab .long B)) := do
  if 2 ^ 63 ≤ x.n.toNat then return none
  if !(← x.keysArePos) then return none
  match kseen x.n (← ValsB.cols x.val) with
  | .error _ => return none
  | .ok (k, _, f) => return some ⟨k.toUSize, ← Arr.pos k.toUSize, ← ValsB.gather k.toUSize f x.val⟩

/-- **`distinct(x)` as its text** `dom(x) asc(ran(agg(x°, at(0)))) x`: `Λ(x°)` (each value to its positions,
ascending), `at(0)` of each list (the pairs `(ys, 0)`, `atRow`) the first position of each value, their `ran`
numbered by `asc`, then `dom(x)` before and `x` after (`comp`). -/
def distinctText {B : Obj} (x : Tab .long B) : Except String (Tab .long B) := do
  let c ← x.conv
  let L ← Tab.lam c.key c
  let z ← Arr.zeros .i64 L.n
  let H ← Tab.atRow (B := .long) (N := .long) ((L.val, z) : Vals (.prod (.arr .long) .long) L.n)
  let G ← (⟨L.n, L.key, (L.val, z)⟩ : Tab B (.prod (.arr .long) .long)).comp H
  let S ← Tab.asc (← G.ran)
  (← (← x.dom).comp S).comp x

/-- **`distinct(x) = firstOcc(x) x`**: `distinctRuns` where it answers, else `distinctText`. -/
def distinct {B : Obj} (x : Tab .long B) : Except String (Tab .long B) := do
  match ← x.distinctRuns with
  | some t => pure t
  | none => x.distinctText

end Tab

end Rel