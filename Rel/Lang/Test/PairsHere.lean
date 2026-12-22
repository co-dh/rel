module public meta import Lean.Elab.Command public section

namespace Rel.Lang.Test
open Lean Elab Command

/-- `#pairs_here p`: the constants `rel`, `den`, `_mono` this module, no import, declares under the program `p`. -/
elab "#pairs_here " p:ident : command => do
  let env ← getEnv
  let n ← liftCoreM (realizeGlobalConstNoOverload p)
  let cs := env.constants.map₂.foldl (init := #[]) fun l c _ => match c with
    | .str _ s => if n.isPrefixOf c && !c.isInternalDetail && (env.getModuleIdxFor? c).isNone &&
        (s == "rel" || s == "den" || s.endsWith "_mono") then l.push (toString (c.replacePrefix n .anonymous)) else l
    | _ => l
  logInfo (" ".intercalate (cs.qsort (· < ·)).toList)

end Rel.Lang.Test
