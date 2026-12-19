module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean.Compile
public meta import Rel.Lang.RelCompile
public meta import Rel.Programs.Prelude.Lean.Compile

@[expose] public section

/-! # q's `any … by` on a pulled-back predicate: Frobenius T3′ (`doc/rel-architecture.zh.typ`, use 1 of `∃_f`)

`c : N ⟶ K` sends a row position to its group, `Q ⊑ 𝟙_K` is a set of groups. `pull(c, Q)` keeps the rows whose group is
in `Q`, and `any(c, …)` takes their groups back: for a simple `c` that is `ran(c) ∩ Q` (T3′), the program `outRan`.
Rows 0 1 | 2 3 | 4 5 fall in groups A B C and `Q = {A, C}`, so A and C remain. -/

rel_module

namespace Rel.Programs.anyPull

open Rel Rel.Prog Rel.Prelude

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5

/-- the group of each row -/
def c : N ⟶ K := {(0, K.A), (1, K.A), (2, K.B), (3, K.B), (4, K.C), (5, K.C)}
/-- the groups kept -/
def Q : K ⟶ K := {(K.A, K.A), (K.C, K.C)}
def out : K ⟶ K := any c (pull c Q)
def outRan : K ⟶ K := ran c ⊓ Q

theorem qCorefl : Q ≤ 𝟙 := calc
  Q ≤ 𝟙 := by rel_step [Q] (sup_le (litDiagLe K.A) (litDiagLe K.C))

-- `c` simple is a hypothesis: no law decides it for a literal of several pairs
theorem ranLaw (hc : c° ≫ c ≤ 𝟙) : out = outRan := calc
  out = ran (dom (c ≫ Q) ≫ c) := by rel_step [out, any, pull] rfl
  _   = ran c ⊓ Q              := ranDomComp qCorefl hc
  _   = outRan                 := by rel_step [outRan] rfl

set_option rel_compile.src true
#rel_compile prog

#guard match prog.out with
  | .ok t => let e : List (K.El × K.El) := [(K.A, K.A), (K.C, K.C)]
    t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false

#guard match prog.outRan with
  | .ok t => let e : List (K.El × K.El) := [(K.A, K.A), (K.C, K.C)]
    t.toList.all e.contains && e.all t.toList.contains
  | .error _ => false

end Rel.Programs.anyPull
