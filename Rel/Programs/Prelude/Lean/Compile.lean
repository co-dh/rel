module public import Rel.Programs.Prelude.Lean
public import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! The program of `Rel.Programs.Prelude.Lean` compiled: kept apart so the prelude's declarations, which every
    program imports, do not depend on the compiler. -/

open Rel Rel.Prog
open scoped Computability

namespace Rel.Prelude

-- the declarations the pipeline cannot run yet, each with why, and those naming them: the program is the rest, and
-- this list may only shrink (/data/tmp/e1/gaps.md)
/--
error: #rel_compile: `Rel.Prelude.cat`: the converse of π₁ does not run on demand, so R° reads R whole: [A]×[A] has no universe; compose a set of its elements before it (§a); with the number checks left to each use: the converse of π₁ does not run on demand, so R° reads R whole: [A]×[A] has no universe; compose a set of its elements before it (§a)
---
error: #rel_compile: `Rel.Prelude.snag`: Bag(B) has no object in a rel_program; write the program as a rel_module; with the number checks left to each use: Bag(B) has no object in a rel_program; write the program as a rel_module
---
error: #rel_compile: `Rel.Prelude.P`: #rel_compile: `Rel.Core.MonoRelator.map`: its type Type u is no relation `A ⟶ B`
---
error: #rel_compile: `Rel.Prelude.lplus`: #rel_compile: `Rel.Core.MonoRelator.map`: its type Type u is no relation `A ⟶ B`
---
error: #rel_compile: `Rel.Prelude.N`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.zipN`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.zipF`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.trans`: the binder n is neither an object nor an explicit relation
---
error: #rel_compile: `Rel.Prelude.setifyN`: the binder n is neither an object nor an explicit relation
-/
#guard_msgs (whitespace := lax) in
#rel_compile prelude from Rel.Programs.Prelude.Lean

end Rel.Prelude
