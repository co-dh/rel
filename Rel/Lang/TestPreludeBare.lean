module public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean @[expose] public section

/-! A prelude word is written bare (`progLinter` of `Rel.Lang.RelAttr`, owner 2026-12-15): `trans` is the prelude's,
    over Mathlib's `trans` and core's `Trans.trans`, by the prelude's alias `Rel.trans`, also where a tactic needs one
    constant (`unfold`); a qualified spelling is refused, a name literal is not. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Lang.TestPreludeBare

example {A : Obj} {n : ℕ} : (trans : (A.vec n).P ⟶ A.P.vec n) = trans := by unfold trans; rfl

/-- error: `Prelude.trans` is the prelude word `trans`; write it bare: the prelude is the language's built-in vocabulary -/
#guard_msgs in
example {A : Obj} {n : ℕ} : (Prelude.trans : (A.vec n).P ⟶ A.P.vec n) = trans := rfl

/-- error: `Rel.Prelude.sum` is the prelude word `sum`; write it bare: the prelude is the language's built-in vocabulary -/
#guard_msgs in
example : (sum : Obj.long.L ⟶ Obj.long) = sum := by unfold Rel.Prelude.sum; rfl

#guard ``Rel.Prelude.sum == `Rel.Prelude.sum

end Rel.Lang.TestPreludeBare
