module

public import Rel.Lang.PreludePrefix
public import Rel.Lang.PreludeSuffix
public import Rel.Lang.PreludeFilter
public import Rel.Lang.PreludeTakewhile
public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeTails
public import Rel.Lang.PreludeSetify
public import Rel.Lang.PreludeTau
public import Rel.Lang.PreludeInits
public import Rel.Lang.PreludeLoop
public import Rel.Lang.PreludeStar
public import Rel.Lang.PreludeDfn
public import Rel.Lang.PreludeOrd
public import Rel.Lang.PreludeThinL
public import Rel.Lang.PreludePositions
public import Rel.Lang.PreludeMerge
public import Rel.Lang.PreludeCat
public import Rel.Lang.PreludeSnoc
public import Rel.Lang.PreludeTakeDrop
import Lean
meta import Rel.Programs.Prelude.Source

@[expose] public section

/-! The coverage check enumerates the prelude definitions eligible for fusion in `Expand.useDef`. A fused
    definition needs a checker equation or an explicit reason that the unrestricted denotation cannot use one. -/

namespace Rel.Lang

/-- The unrestricted `Val` of a calc theorem carries none of these execution-side hypotheses. -/
meta def unfoldExemptions : List (Lean.Name × String) :=
  [(`Rel.Programs.prelude.length, "the source count wraps on lists of length ≥ 2^63, which the row excludes"),
   (`Rel.Programs.prelude.positions, "the source counts prefixes with length; the body theorem needs Short"),
   (`Rel.Programs.prelude.asc, "the source enumerates a set; the body theorem needs a bounded sorted enumeration")]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let rules := Embed.unfoldRules.getState env
  let defs := Programs.prelude.filterMap fun
    | .defn _ n ps (.rel _) _ => some (Parse.constOf `Rel.Programs.prelude n, ps.length)
    | _ => none
  let fused := defs.filterMap fun (name, arity) => do
    let row ← prims.find? (·.prelude == some name)
    if row.sig.1.length == arity then some name else none
  let missing := fused.filter fun n => (rules.find? n).isNone && (unfoldExemptions.lookup n).isNone
  unless missing.isEmpty do
    throwError "fused prelude definitions with no rel_unfold equation or exemption: {missing}"
  let stale := unfoldExemptions.filter fun (n, _) => !fused.contains n || (rules.find? n).isSome
  unless stale.isEmpty do
    throwError "stale fused prelude unfolding exemptions: {stale.map (·.1)}"

end Rel.Lang
