module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! Stage 1 of `doc/dataframe-design.zh.typ` (§6): a two-column frame filtered, grouped by its key and summed per
    group, in the design's position form (§1.2, §2, §3.1), positions `P` standing for `N` below `m = 8`.

    `out` is the program as the design writes it: the frame `x` (schema `S = {k : K, v : N}`, the product `K × N`) is
    its parameter, each column its projection. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Lang.TestFrame

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
abbrev P : Obj := Obj.long
def P.U : P ⟶ P := range 0 7

def big : N ⟶ N := Row.dom ((«<» N.U)° ≫ ({(2, ())} : N ⟶ Obj.one))
def keep (x : P ⟶ K × N) : P ⟶ P := Row.dom (x ≫ π₂ ≫ big)
def groups (x : P ⟶ K × N) : K ⟶ P := (keep x ≫ x ≫ π₁)°
def out (x : P ⟶ K × N) : K ⟶ N := Row.dom (groups x) ≫ Λ (groups x) ≫ elems ≫ L (x ≫ π₂) ≫ sum

def x₁ : P ⟶ K × N :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
def out₁ : K ⟶ N := out x₁

#rel_compile prog

-- by hand: `keep` is the positions 0 1 2 4 7; A's are 1 4 7 (3+7+3), B's 0 2 (5+5), C has none. B's two rows both
-- hold 5: the sum runs over positions, so they count twice.
#guard (prog.out₁.map Tab.toList).toOption == some [(K.A, 13), (K.B, 10)]

end Rel.Lang.TestFrame
