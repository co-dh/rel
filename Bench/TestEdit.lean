module public import Bench.Edit
public import Rel.Lang.TestEdit public meta import Bench.Edit public meta import Rel.Lang.TestEdit @[expose] public section

/-! The string edit at length ≤ 2 (`Bench.Edit`): the specification `Λ(edit°) est(R)` and the tabulation `mle` on
    every pair of strings of length ≤ 2 over `{a,b}`, their lengths against `Rel.Lang.TestEdit.cost`, the
    edit-distance recursion on `List`. -/

namespace Bench.TestEdit

open Rel.Programs.Edit Rel.Lang.TestEdit Bench.Edit

/-- The pairs `D r₂` holds, the strings of length ≤ 2 over `{a,b}`. -/
def pairs : List (List A.El × List A.El) :=
  let s : List (List A.El) := [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]
  s.flatMap fun x => s.map (x, ·)

-- `mle` on the 49 pairs: one sequence per pair, of the recursion's length
#guard match prog.Dmle₂ with
  | .ok t => pairs.all (fun p => (t.toList.filter (·.1 == p)).length == 1) &&
      t.toList.all fun ((x, y), e) => e.length == cost (chars x) (chars y)
  | .error _ => false
-- `D mle ⊑ spec` and their lengths: every pair has shortest sequences, each of the recursion's length, and `mle`'s
-- is one of them
#guard match prog.Dmle₂, prog.spec₂ with
  | .ok m, .ok s => pairs.all (fun p => s.toList.any (·.1 == p)) &&
      s.toList.all (fun ((x, y), e) => e.length == cost (chars x) (chars y)) && m.toList.all s.toList.contains
  | _, _ => false

end Bench.TestEdit
