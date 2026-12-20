module public import Rel.Programs.Prelude.Lean
public import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The program of `Rel.Programs.Prelude.Lean` compiled: kept apart so the prelude's declarations, which every
    program imports, do not depend on the compiler. -/

open Rel Rel.Prog
open scoped Computability

namespace Rel.Prelude

-- the declarations the pipeline cannot run yet, each with why, and those naming them: the program is the rest, and
-- this list may only shrink (/data/tmp/e1/gaps.md)
/--
error: #rel_compile: `Rel.Prelude.cat`: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a); with the number checks left to each use: ⊤'s target: [A]×[A] has no universe; compose a set of its elements before it (§a)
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
---
error: #rel_compile: no `Rel.Prelude.length.den`: #rel_compile reify: `Rel.Prelude.length`: a literal at Obj.one ⟶ B, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Prelude.sum.den`: #rel_compile reify: `Rel.Prelude.sum`: a literal at Obj.one ⟶ B, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Prelude.iasc.den`: #rel_compile reify: `Rel.Prelude.iasc`: a literal at Obj.one ⟶ V, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Prelude.asc.den`: #rel_compile reify: `Rel.Prelude.asc`: a literal at Obj.one ⟶ V, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Prelude.rank.den`: #rel_compile reify: `Rel.Prelude.rank`: a literal at Obj.one ⟶ V, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
---
error: #rel_compile: no `Rel.Prelude.sized.den`: #rel_compile reify: `Rel.Prelude.sized`: no row law's right side is it: fun a
    b =>
  a = b ∧ (GT.gt (2 ^ 63) ∘ List.length) a
---
error: #rel_compile: no `Rel.Prelude.positions.den`: #rel_compile reify: `Rel.Prelude.positions`: a literal at Obj.one ⟶ V, an object no declaration fixes: its table is built at a closed object only: {((),
    0)}
-/
#guard_msgs (whitespace := lax) in
#rel_compile prelude from Rel.Programs.Prelude.Lean

end Rel.Prelude
