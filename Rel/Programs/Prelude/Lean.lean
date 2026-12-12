import Rel.Lang.Laws.Allegory
-- the program-module linter (`progLinter`) runs only where `RelAttr` is imported; `RelAttr` is no `module`, so
-- neither is this file
import Rel.Lang.RelAttr

/-! # The prelude as `@[rel]` Lean declarations, written by hand (owner 12-12, no generator), standing alone: it
    imports nothing of `rel_program prelude` (`Source.lean`). Ported programs import this module; the old prelude
    stays until the last `rel_program` is ported. A row that only restates a Mathlib law is not ported: the law joins
    by `attribute [rel law]` and callers cite the Mathlib name. -/

namespace Rel.Prelude

end Rel.Prelude
