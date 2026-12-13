import Rel.Programs.Prelude.Source
import Rel.Programs.Prelude.Lean

/-! `make prelude-sync`: every definition row of the `rel_program` prelude (`Rel.Programs.prelude`, read from the
    registry `rel_program` fills, `Expand.relRegistry`) has a same-named declaration in the embedded prelude
    `Rel.Prelude`, or an entry of `allow` naming the declaration that stands for it. Run by `lean`, not a case of the
    `gates` executable: linking the registry into it would compile RelRun's and Mathlib's C objects for one more exe. -/

open Lean Rel.Lang

/-- The rows `Rel.Prelude` writes under another name or takes from `Rel.Prog`, Lean or Mathlib: the row, the
    declaration that stands for it (a wrong name fails to elaborate), why. -/
def allow : List (String × Name × String) := [
  ("dom", ``Rel.Prog.dom, "Rel.Prog's, shared with every program"),
  ("ran", ``Rel.Prog.ran, "Rel.Prog's, shared with every program"),
  ("frac", ``Rel.Prog.symDiv, "Rel.Prog's symmetric division"),
  ("lt", ``LT.lt, "Lean's < on A.El (Obj.instLinearOrder); the pairs in order are cor (· < ·)"),
  ("le", ``Rel.Prog.leq, "Lean's ≤ on A.El, Rel.Prog.leq as a relation; in order or equal is cor (· ≤ ·)"),
  ("∈", ``Rel.Prog.«∋», "the converse ∋° of Rel.Prog's ∋"),
  ("≥", ``GE.ge, "Lean's ≥ on A.El, the converse of ≤"),
  (">", ``GT.gt, "Lean's > on A.El, the converse of <"),
  ("≠", ``Rel.Prelude.ne, "renamed: ≠ is not a Lean identifier"),
  ("+", ``Rel.Prelude.add, "renamed: + is Mathlib's sup on A ⟶ B"),
  ("⇒", ``himp, "Mathlib's Heyting implication R ⇨ S on A ⟶ B"),
  ("⊕", ``Rel.Prelude.«term_⊕_», "notation for the sum of relations, in Rel.Lang.Laws.Prog"),
  ("mid", ``Rel.Prelude.In, "renamed In (owner's name in Lean.lean); same body ⟨R°, R⟩"),
  ("star", ``KStar.kstar, "Mathlib's Kleene star R∗ of the endo-relations")]

#eval show CoreM Unit from do
  let env ← getEnv
  let reg := Expand.relRegistry.getState env
  let rows := (Embed.progNames reg `Rel.Programs.prelude).filterMap fun (s, c) =>
    if (reg.exts[c]?).any (·.1.isDef) then some s else none
  if rows.isEmpty then
    throwError "prelude-sync: the registry holds no row of Rel.Programs.prelude: relRegistry not loaded"
  let has (s : String) := env.contains (.str `Rel.Prelude s)
  let errs := rows.filterMap (fun r => if has r || allow.any (·.1 == r) then none else
      some s!"missing: Rel.Programs.prelude row `{r}` has no Rel.Prelude.{r}; add it to Rel/Programs/Prelude/Lean.lean") ++
    allow.filterMap fun (r, _) =>
      if has r then some s!"stale: Rel.Prelude.{r} exists; delete `{r}` from allow in gates/PreludeSync.lean"
      else if !rows.contains r then some s!"stale: `{r}` is no row of Rel.Programs.prelude; delete it from allow"
      else none
  unless errs.isEmpty do throwError "prelude-sync:\n{"\n".intercalate errs}"
  IO.println s!"prelude-sync: {rows.length} rows, {allow.length} allowed: {allow.map (·.1)}"
