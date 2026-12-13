import Rel.Lang.RelCompile

/-! `#rel_compile` in a `rel_module`: the module's plain declarations compiled and run as a `rel_program`. -/

rel_module

namespace Rel.Lang.TestRelCompile
open Rel Rel.Prog

/-- the numbers `0…9` -/
abbrev Num : Obj := Obj.long
/-- its universe: `≤` reads it -/
def U : Num ⟶ Num := range 0 9
/-- `obj K = {a}` -/
abbrev K : Obj := Obj.one
abbrev K.a : K.El := ()
def x : K ⟶ Obj.L Num := {(K.a, [1, 2, 3])}
def run : K ⟶ Num := x ≫ ∋
def above : K ⟶ Num := run ≫ leq U

#rel_compile prog

#guard reprStr (prog.run.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (1 : Int)), ((), 2), ((), 3)])
#guard reprStr (prog.above.map Tab.toList) == reprStr (Except.ok (ε := String) ((List.range 9).map fun i => ((), (i + 1 : Int))))

-- each definition is what its run term means: with GenSound's `run = Tm.den t`, the run computes it
example := x.den
example := run.den
example := above.den

-- a definition with no `den` is reported, never skipped: `twice` takes a parameter
def twice (R : Num ⟶ Num) : Num ⟶ Num := R ≫ R
/--
warning: #rel_compile: no `Rel.Lang.TestRelCompile.twice.den`: its run term reads its parameters (1) from ρ, which no `d.den` states yet
-/
#guard_msgs in
#rel_compile prog1

-- refused: `Relation.TransGen` is no Rel vocabulary, by the linter and by `#rel_compile`, each naming `bad`
/--
error: `Rel.Lang.TestRelCompile.bad`: its body uses [Relation.TransGen], which are not Rel vocabulary: a Rel term is built from Rel constants, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
def bad : Num ⟶ Num := Relation.TransGen (leq U)

-- `prog` above is no declaration of `prog2`: the first error is `bad`'s
/--
error: #rel_compile: `Rel.Lang.TestRelCompile.bad`: no Rel term reads Relation.TransGen
  (leq U): `Relation.TransGen` is neither a law nor a `rel_module` declaration
-/
#guard_msgs in
#rel_compile prog2

-- refused: a `rel_program` is no declaration of a `rel_module`
/--
error: `Rel.Lang.TestRelCompile.madeProg`: its statement uses [Rel.Lang.Program], which are not Rel vocabulary: a Rel term is built from Rel constants, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
-/
#guard_msgs in
rel_program madeProg where
    obj N = 0…3
    r : N ⟶ N ≜ {(1,2)}

end Rel.Lang.TestRelCompile
