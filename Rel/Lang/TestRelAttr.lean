import Rel.Lang.RelAttr
import Rel.Run.Lang.Embed
import Rel.Lang.GenSound

/-! The `@[rel]` attribute and the program-module linter (`Rel.Lang.RelAttr`, `doc/rel-lean-subset.zh.typ` §6): one
    accepted program, a `@[rel den]` theorem, a `rel_program`, and the eight refused forms, each pinned to its exact
    message. -/

namespace Rel.Lang.TestRelAttr
open Rel.Lang

variable {α : Type}

/-! A law module: base laws a program cites, and one unmarked theorem. -/

@[rel law] def r : α → α → Prop := Eq
@[rel law] theorem rEq : (r : α → α → Prop) = Eq := rfl
theorem rEq' : (r : α → α → Prop) = Eq := rfl

-- (2) the vocabulary is checked by the attribute, in any module
/--
error: @[rel] `Rel.Lang.TestRelAttr.offVocab`: its body uses [True], which are not Rel vocabulary: a Rel term is built from `@[rel]` constants, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
@[rel] def offVocab : α → α → Prop := fun _ _ => True

/-! A program module: `RelAttr` decides it by `env.mainModule` under `Rel.Programs`, so the test sets that. -/

run_cmd Lean.modifyEnv fun e => e.setMainModule (`Rel.Programs ++ e.mainModule)

-- accepted: marked declarations, a calc of a cited law and a `rel_step` unfolding a marked definition
#guard_msgs in
@[rel] def s : α → α → Prop := r

#guard_msgs in
@[rel] theorem sEq : (s : α → α → Prop) = Eq := calc
  s = r  := by rel_step [s] rfl
  _ = Eq := rEq

-- (1) an unmarked declaration
/--
error: `Rel.Lang.TestRelAttr.unmarked` is defined in the program module Rel.Programs.Rel.Lang.TestRelAttr without `@[rel]`, and no `rel_program` made it
-/
#guard_msgs in
def unmarked : α → α → Prop := r

-- (3) a base law declared in a program
/--
error: @[rel law] `Rel.Lang.TestRelAttr.lawHere`: the program module Rel.Programs.Rel.Lang.TestRelAttr cites base laws and declares none; prove it by a calc as `@[rel] theorem`, or move it to a law module outside `Rel.Programs`
---
error: `Rel.Lang.TestRelAttr.lawHere`: a theorem of the ported module Rel.Programs.Rel.Lang.TestRelAttr is `@[rel]` and proved by a calc
-/
#guard_msgs in
@[rel law] theorem lawHere : (s : α → α → Prop) = r := rfl

-- (4) a proof that is not one calc
/--
error: `Rel.Lang.TestRelAttr.notCalc`: a `@[rel] theorem` is proved by one `calc` (`:= calc …`)
-/
#guard_msgs in
@[rel] theorem notCalc : (s : α → α → Prop) = r := rfl

-- (5) a calc step by another tactic
/--
error: `Rel.Lang.TestRelAttr.otherTactic`, calc step at line 69: a step is a cited `@[rel]` theorem or `by rel_step [d, …] h`; no other tactic
-/
#guard_msgs in
@[rel] theorem otherTactic : (s : α → α → Prop) = r := calc
  s = r := by rfl

-- (6) a calc step citing an unmarked theorem
/--
error: `Rel.Lang.TestRelAttr.citesUnmarked`, calc step at line 77: `[Rel.Lang.TestRelAttr.rEq']` is no `@[rel]` declaration
-/
#guard_msgs in
@[rel] theorem citesUnmarked : (r : α → α → Prop) = Eq := calc
  r = Eq := rEq'

-- (9) an unmarked theorem in a ported module (one that does not import the old prelude `Source`)
/--
error: `Rel.Lang.TestRelAttr.sEqPlain`: a theorem of the ported module Rel.Programs.Rel.Lang.TestRelAttr is `@[rel]` and proved by a calc
-/
#guard_msgs in
theorem sEqPlain : (s : α → α → Prop) = Eq := rfl

-- (10) `@[rel den]`, a migration leaf of the old prelude's modules, in a ported module
/--
error: `Rel.Lang.TestRelAttr.sEqDen`: `@[rel den]` is a migration leaf of a `rel_program` module; in the ported module Rel.Programs.Rel.Lang.TestRelAttr prove it by a calc
-/
#guard_msgs in
@[rel den] theorem sEqDen : (s : α → α → Prop) = Eq := by
  funext a b
  rfl

-- (11) a one-step calc citing one theorem: a restatement
/--
error: `Rel.Lang.TestRelAttr.wrap`: a one-step calc citing `rEq` restates it; delete `Rel.Lang.TestRelAttr.wrap` and cite `rEq`
-/
#guard_msgs in
@[rel] theorem wrap : (r : α → α → Prop) = Eq := calc
  r = Eq := rEq

-- (12) a one-step calc that only unfolds a definition: true by definition
/--
error: `Rel.Lang.TestRelAttr.unfoldOnly`: a one-step calc `rel_step [[s]] rfl` holds by definition; delete `Rel.Lang.TestRelAttr.unfoldOnly` and unfold at the use (`by rel_step [[s]] …`)
-/
#guard_msgs in
@[rel] theorem unfoldOnly : (s : α → α → Prop) = r := calc
  s = r := by rel_step [s] rfl

-- (7) `@[rel den]` on a definition
/--
error: @[rel den] `Rel.Lang.TestRelAttr.denDef`: only a theorem is proved by a plain Lean proof; a definition is `@[rel]`
---
error: `Rel.Lang.TestRelAttr.denDef` is defined in the program module Rel.Programs.Rel.Lang.TestRelAttr without `@[rel]`, and no `rel_program` made it
-/
#guard_msgs in
@[rel den] def denDef : α → α → Prop := r

-- (8) a hand `def : Program`: its type is no rel_program check
/--
error: `Rel.Lang.TestRelAttr.handProg` is defined in the program module Rel.Programs.Rel.Lang.TestRelAttr without `@[rel]`, and no `rel_program` made it
-/
#guard_msgs in
def handProg : Program := []

-- accepted: the constant `rel_program` defines, admitted by the registry entry its elaborator writes
#guard_msgs in
rel_program madeProg where
    obj N = 0…3
    r : N ⟶ N ≜ {(1,2)}

run_cmd Lean.modifyEnv fun e => e.setMainModule (e.mainModule.replacePrefix `Rel.Programs .anonymous)

end Rel.Lang.TestRelAttr
