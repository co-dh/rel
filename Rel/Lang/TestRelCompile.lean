module public import Rel.Lang.RelCompile
public import Rel.Lang.PreludeLeanDen
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Lang.PreludeLeanDen public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

set_option rel_compile.plan true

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

open Rel.Prelude in
/-- `setify ≫ est` of a list runs the list row on the list, no sorting `setify` (`estList`) -/
def leastL : K ⟶ Num := x ≫ setify ≫ est (leq U)

section
set_option trace.rel_compile.fuse true
/--
trace: [rel_compile.fuse] Rel.Prelude.estList runs [Prelude.setify, Prelude.est (leq U)] as 1 operands
-/
#guard_msgs in
#rel_compile prog
end

#guard reprStr (prog.leastL.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (1 : Int))])
#guard reprStr (prog.run.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (1 : Int)), ((), 2), ((), 3)])
#guard reprStr (prog.six.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (6 : Int))])
#guard reprStr (prog.above.map Tab.toList) == reprStr (Except.ok (ε := String) ((List.range 9).map fun i => ((), (i + 1 : Int))))

-- each definition is what its run term means: with GenSound's `run = Tm.den t`, the run computes it
example := x.den
example := run.den
example := above.den

-- a parameter is read from the slot of ρ the run term binds it at: `twice.den : Tm.den ρ t = twice (ρ k Num Num)`
def twice (R : Num ⟶ Num) : Num ⟶ Num := R ≫ R
#guard_msgs in
#rel_compile prog1

-- a fold's seed is the call argument `Val.args` binds, read back by `Val.bind_self`
example := total.den
example := six.den
example := @twice.den

-- the table each definition runs to is its relation, with no premise left on a valuation
example : ∀ T, prog.above = .ok T → T.WF ∧ Rep.rep T = above := prog.above.sound
example : ∀ T, prog.six = .ok T → T.WF ∧ Rep.rep T = six := prog.six.sound

-- refused: `Relation.TransGen` is no Rel vocabulary, by the linter and by `#rel_compile`, each naming `bad`
/--
error: `Rel.Lang.TestRelCompile.bad`: its body uses [Relation.TransGen], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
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

end Rel.Lang.TestRelCompile

/-! `open Rel.Prelude` opens the program `#rel_compile prelude` compiled: `τ` and `sum` resolve to its definitions. -/

namespace Rel.Lang.TestRelCompile.Opened
open Rel Rel.Prog Rel.Prelude

-- an earlier `#rel_compile`'s program is read as an imported one: this section declares its own objects and words
abbrev Num : Obj := Obj.long
def U : Num ⟶ Num := range 0 9
abbrev K : Obj := Obj.one
abbrev K.a : K.El := ()
def x : K ⟶ Obj.L Num := {(K.a, [1, 2, 3])}
def xs : K ⟶ Obj.long.L := {(K.a, [1, 2, 3])}
def single : K ⟶ Obj.long.L.P := xs ≫ τ
def summed : K ⟶ Obj.long := xs ≫ sum
/-- the set `{1, 2, 3}`: `est` is the held prelude word, whose program runs the list row on the set's array (`estSet`) -/
def least : K ⟶ Num := Λ (x ≫ ∋) ≫ est (leq U)

-- what an earlier `#rel_compile` left out is this program's too: `bad`, with its error; the rest is read from its program
/--
error: #rel_compile: `Rel.Lang.TestRelCompile.bad`: no Rel term reads Relation.TransGen
  (leq TestRelCompile.U): `Relation.TransGen` is neither a law nor a `rel_module` declaration
-/
#guard_msgs in
#rel_compile prog

#guard reprStr (prog.single.map fun t => t.toList.map fun (u, s) => (u, Obj.elems s)) == reprStr (Except.ok (ε := String) [((), [[(1 : Int), 2, 3]])])
#guard reprStr (prog.summed.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (6 : Int))])
#guard reprStr (prog.least.map Tab.toList) == reprStr (Except.ok (ε := String) [((), (1 : Int))])

-- each literal is cited by its own `den`, never another program's same-named `x`
example := xs.den
example := summed.den

-- refused: `Row.elems` is the row `elems : P(B) ⟶ [B]`, which `wrongRow` uses at `Num ⟶ Num`
def _root_.Rel.Prog.Row.elems : Num ⟶ Num := U ≫ 𝟙
def wrongRow : Num ⟶ Num := Row.elems

/--
error: #rel_compile: `Rel.Lang.TestRelCompile.bad`: no Rel term reads Relation.TransGen
  (leq TestRelCompile.U): `Relation.TransGen` is neither a law nor a `rel_module` declaration
---
error: #rel_compile: `Rel.Lang.TestRelCompile.Opened.wrongRow`: `Rel.Prog.Row.elems` is used at Num ⟶ Num, but its rows [elems : P(B) ⟶ [B]] take other objects
-/
#guard_msgs in
#rel_compile progRow
example : ∀ T, progRow.elems = .ok T → T.WF ∧ Rep.rep T = Rel.Prog.Row.elems := progRow.elems.sound

-- `𝟙` holds at every number and runs on `U` alone: its run is not `same`, so it has no `sound`
def same : Num ⟶ Num := 𝟙

/--
error: #rel_compile: `Rel.Lang.TestRelCompile.bad`: no Rel term reads Relation.TransGen
  (leq TestRelCompile.U): `Relation.TransGen` is neither a law nor a `rel_module` declaration
---
error: #rel_compile: `Rel.Lang.TestRelCompile.Opened.wrongRow`: `Rel.Prog.Row.elems` is used at Num ⟶ Num, but its rows [elems : P(B) ⟶ [B]] take other objects
---
error: #rel_compile: no `same.sound`: `Rel.Lang.TestRelCompile.Opened.same` holds on all of Num, and its run only on the universe of Num: write that universe `U` in its body, `U ≫ …`, at the start
-/
#guard_msgs in
#rel_compile progUni

end Rel.Lang.TestRelCompile.Opened
