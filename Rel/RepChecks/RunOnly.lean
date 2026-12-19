module public import Rel.Kernel.Coc public meta import Rel.Kernel.Coc public import Rel.Kernel.RunOnly public meta import Rel.Kernel.RunOnly @[expose] public section

/-! Every name in the run-only linter's tables is a declaration: a renamed one would otherwise drop out of the refused
set or the allowed one silently. `run_meta` and not `#guard`, which cannot read the environment. -/

open Lean Rel.RunOnly in
run_meta do
  for n in prims ++ packers do
    unless (← getEnv).contains n do throwError "run-only tables name `{n}`, which is not a declaration"
