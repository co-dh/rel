module 
public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Lang.RelCompile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

/-! # q's `all … by`: every row of a group satisfies `P` (`doc/rel-architecture.zh.typ`, use 2 of `∀_f`)

`f : N ⟶ K` sends a row position to its group, `P ⊑ 𝟙_N` is the set of passing rows. `all(f, P)` is the set of groups
of `ran f` all of whose rows pass; it is written with `-` (`¬∃¬`, prelude), `outDiv` writes the same set with `\`.
Rows 0 1 | 2 3 | 4 5 fall in groups A B C, and row 5 fails, so only A and B pass. -/

rel_module

namespace Rel.Programs.allBy

open Rel Rel.Prog Rel.Prelude

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5

/-- the group of each row -/
def f : N ⟶ K := {(0, K.A), (1, K.A), (2, K.B), (3, K.B), (4, K.C), (5, K.C)}
/-- the rows that pass -/
def P : N ⟶ N := {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)}
def out : K ⟶ K := all f P
def outDiv : K ⟶ K := ran f ⊓ f \ (P ≫ f)

theorem pCorefl : P ≤ 𝟙 := calc
  P ≤ 𝟙 := by rel_step [P] (sup_le (litDiagLe (A := N) 0) (sup_le (litDiagLe (A := N) 1)
    (sup_le (litDiagLe (A := N) 2) (sup_le (litDiagLe (A := N) 3) (litDiagLe (A := N) 4)))))

theorem divLaw : outDiv = out := calc
  outDiv = ran f ⊓ f \ (P ≫ f)         := by rel_step [outDiv] rfl
  _      = ran f - ran ((dom f - P) ≫ f) := ranLdivSdiff pCorefl
  _      = out                          := by rel_step [out, all] rfl

-- the den simp set does not close the left division (`f \ (P ≫ f)`, as Test/AC's `z`): `outDiv` runs, its den is `divLaw`
/--
error: #rel_compile: no `Rel.Programs.allBy.outDiv.den`: #rel_compile reify: `Rel.Programs.allBy.outDiv`: no object of the term ((Lang.Tm.prim
          Lang.ranRow).arg
      (Lang.Tm.call [] `Rel.Programs.allBy.f none [] prog.f.s)).meet
  ((Lang.Tm.call [] `Rel.Programs.allBy.f none [] prog.f.s).ldiv
    ((Lang.Tm.call [] `Rel.Programs.allBy.P none [] prog.P.s).comp
      (Lang.Tm.call [] `Rel.Programs.allBy.f none [] prog.f.s))
    Lang.Tm.id Lang.Tm.id) is fixed by the Lean term
-/
#guard_msgs in
#rel_compile prog

#guard match prog.out with
  | .ok t => let e : List (K.El × K.El) := [(K.A, K.A), (K.B, K.B)]
    t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false

#guard match prog.outDiv with
  | .ok t => let e : List (K.El × K.El) := [(K.A, K.A), (K.B, K.B)]
    t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false

end Rel.Programs.allBy
