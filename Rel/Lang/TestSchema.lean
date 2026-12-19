module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! A program's schema (PLAN D.11): `S = schema [k : K, v : N]` is the object `K × N` (`Schema.obj`), so a table at
    `S` is one at `K × N` and its columns `k`, `v` are `π₁`, `π₂`. The text front end's `Schema` functions are
    in `TestSchemaText`. -/

namespace Rel.Lang.TestSchema
open Rel Rel.Prog Rel.Prelude

/-- `{A,B,C}` -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
abbrev P : Obj := Obj.long
def P.U : P ⟶ P := range 0 2
def S : Obj := schema [k : K, v : N]
def y : P ⟶ K × N := {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 7))}
def x : P ⟶ S := y
def k : P ⟶ K := x ≫ (π₁ : K × N ⟶ K)
def v : P ⟶ N := x ≫ (π₂ : K × N ⟶ N)

/--
warning: #rel_compile: no `Rel.Lang.TestSchema.k.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Lang.TestSchema.v.den`: simp leaves both sides with the same constants, arranged differently
-/
#guard_msgs in
#rel_compile prog

#guard (prog.k.map Tab.toList).toOption == some [(0, K.B), (1, K.A), (2, K.B)]
#guard (prog.v.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 7)]

/-! A column name twice is refused by the schema reader (`Compile.schemaDecl?`, `Schema.check`). -/
namespace Twice

def T : Obj := schema [k : Obj.long, k : Obj.long]

/-- error: #rel_compile: `Rel.Lang.TestSchema.Twice.T`: column 'k' appears twice in schema [k, k] -/
#guard_msgs in
#rel_compile prog

end Twice

end Rel.Lang.TestSchema
