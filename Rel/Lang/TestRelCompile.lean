import Rel.Lang.RelCompile
import Rel.Programs.Prelude.Lean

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
/-- the terminal object `1 = {∗}` as a literal's source, and `Obj.long`, neither declared by the program -/
def total : Obj.long.L ⟶ Obj.long := ⦇{((), 0)}, plus⦈
def six : K ⟶ Obj.long := ({(K.a, [1, 2, 3])} : K ⟶ Obj.long.L) ≫ total

#rel_compile prog

#guard reprStr (prog.run.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (1 : Int)), ((), 2), ((), 3)])
#guard reprStr (prog.six.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (6 : Int))])
#guard reprStr (prog.above.map Tab.toList) == reprStr (Except.ok (ε := String) ((List.range 9).map fun i => ((), (i + 1 : Int))))

-- each definition is what its run term means: with GenSound's `run = Tm.den t`, the run computes it
example := x.den
example := run.den
example := above.den

-- a definition with no `den` is reported, never skipped: `twice` takes a parameter
def twice (R : Num ⟶ Num) : Num ⟶ Num := R ≫ R
/--
warning: #rel_compile: no `Rel.Lang.TestRelCompile.total.den`: simp leaves the run term's side with [Rel.Lang.Val.bind, Rel.Lang.Val.empty, Rel.Obj.one]
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.six.den`: simp leaves the run term's side with [Rel.Lang.TestRelCompile.x, Rel.Lang.Val.bind, Rel.Lang.Val.empty, Rel.Obj.one]
---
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
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.total.den`: simp leaves the run term's side with [Rel.Lang.Val.bind, Rel.Lang.Val.empty, Rel.Obj.one]
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.six.den`: simp leaves the run term's side with [Rel.Lang.TestRelCompile.x, Rel.Lang.Val.bind, Rel.Lang.Val.empty, Rel.Obj.one]
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.twice.den`: its run term reads its parameters (1) from ρ, which no `d.den` states yet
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

/-! `open Rel.Prelude` opens the program `#rel_compile prelude` compiled: `τ` and `sum` resolve to its definitions. -/

namespace Rel.Lang.TestRelCompile.Opened
open Rel Rel.Prog Rel.Prelude

abbrev K : Obj := Obj.one
abbrev K.a : K.El := ()
def xs : K ⟶ Obj.long.L := {(K.a, [1, 2, 3])}
def single : K ⟶ Obj.long.L.P := xs ≫ τ
def summed : K ⟶ Obj.long := xs ≫ sum

-- the module's declarations above are this program's too, `bad` left out with its error
/--
error: #rel_compile: `Rel.Lang.TestRelCompile.bad`: no Rel term reads Relation.TransGen
  (leq U): `Relation.TransGen` is neither a law nor a `rel_module` declaration
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.total.den`: simp leaves the run term's side with [Rel.Lang.Val.bind, Rel.Lang.Val.empty, Rel.Obj.one]
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.six.den`: simp leaves the run term's side with [Rel.Lang.TestRelCompile.x, Rel.Lang.Val.bind, Rel.Lang.Val.empty, Rel.Obj.one]
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.twice.den`: its run term reads its parameters (1) from ρ, which no `d.den` states yet
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.Opened.xs.den`: simp leaves the run term's side with [Rel.Lang.TestRelCompile.x]
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.Opened.single.den`: simp leaves the run term's side with [Rel.Lang.TestRelCompile.x, Rel.Lang.memDen]
---
warning: #rel_compile: no `Rel.Lang.TestRelCompile.Opened.summed.den`: simp leaves the run term's side with [Rel.Lang.TestRelCompile.x, Rel, Rel.Lang.Val.bind, Rel.Lang.Val.empty, Nat, instOfNatNat]
-/
#guard_msgs in
#rel_compile prog

#guard reprStr (prog.single.map Tab.toList) == reprStr (Except.ok (ε := String) [((), [[(1 : Int), 2, 3]])])
#guard reprStr (prog.summed.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (6 : Int))])

end Rel.Lang.TestRelCompile.Opened
