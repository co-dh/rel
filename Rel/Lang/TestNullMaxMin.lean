module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! `max`/`min` on `1+N` order null below every value (CLAUDE.md, Null): `max(0N,5) = 5`, `min(0N,5) = 0N`,
    `max(0N,0N) = 0N`, written as compositions on the sum; a null is read back as 40 (on the fixture of `TestFrameCols`). -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Lang.TestNullMaxMin

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2

/-- `k = B A B C A C B A`, `v = 5 3 5 1 7 2 1 3`. -/
def x : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
def nc : Obj.long ⟶ Obj.one + Obj.long := Row.dom x ≫ tot ({(0, 5), (2, 5), (4, 7), (7, 3)} : Obj.long ⟶ Obj.long)
def nd : Obj.long ⟶ Obj.one + Obj.long := Row.dom x ≫ tot ({(0, 2), (1, 9), (4, 1), (6, 6)} : Obj.long ⟶ Obj.long)
def k5 : Obj.long ⟶ Obj.one + Obj.long := Row.dom x ≫ (⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 5)} : Obj.one ⟶ Obj.long) ≫ inr
/-- null below every value: a null side gives the other, two values their `max` -/
def maxO : (Obj.one + Obj.long) × (Obj.one + Obj.long) ⟶ Obj.one + Obj.long :=
  pair (π₁ ≫ inl°) π₂ ≫ π₂ ⊔ pair (π₂ ≫ inl°) π₁ ≫ π₂ ⊔ pair (π₁ ≫ inr°) (π₂ ≫ inr°) ≫ Row.max ≫ inr
/-- a null side gives the null, two values their `min` -/
def minO : (Obj.one + Obj.long) × (Obj.one + Obj.long) ⟶ Obj.one + Obj.long :=
  π₁ ≫ inl° ≫ inl ⊔ π₂ ≫ inl° ≫ inl ⊔ pair (π₁ ≫ inr°) (π₂ ≫ inr°) ≫ Row.min ≫ inr
def mx : Obj.long ⟶ Obj.long := pair nc nd ≫ maxO ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def mn : Obj.long ⟶ Obj.long := pair nc nd ≫ minO ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def mx5 : Obj.long ⟶ Obj.long := pair nc k5 ≫ maxO ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def mn5 : Obj.long ⟶ Obj.long := pair nc k5 ≫ minO ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
/-- `+ -` propagate the null, as q's `1+0N = 0N` -/
def vpl : Obj.long ⟶ Obj.long := pair nc nd ≫ plus ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def vmi : Obj.long ⟶ Obj.long := pair nc nd ≫ minus ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
/-- the verbs themselves at `1+N`: one `kscan` of `nulVerb`'s op, equal to the compositions `maxO`/`minO` -/
def wmx : Obj.long ⟶ Obj.long := pair nc nd ≫ Row.max ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def wmn : Obj.long ⟶ Obj.long := pair nc nd ≫ Row.min ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def wmx5 : Obj.long ⟶ Obj.long := pair nc k5 ≫ Row.max ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def wmn5 : Obj.long ⟶ Obj.long := pair nc k5 ≫ Row.min ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
/-- `*` propagates the null as `+ -` do -/
def vti : Obj.long ⟶ Obj.long := pair nc nd ≫ Row.times ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
/-- the column as a list, null among its values, folded by `maxO` from the null -/
def ls : Obj.one ⟶ (Obj.one + Obj.long).L := Λ ((⊤ : Obj.one ⟶ Obj.long) ≫ nc) ≫ Row.elems
def lmx : Obj.one ⟶ Obj.long := ls ≫ ⦇inl, maxO⦈ ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]

#rel_compile prog

#guard (prog.mx.map Tab.toList).toOption == some [(0, 5), (1, 9), (2, 5), (3, 40), (4, 7), (5, 40), (6, 6), (7, 3)]
#guard (prog.mn.map Tab.toList).toOption == some [(0, 2), (1, 40), (2, 40), (3, 40), (4, 1), (5, 40), (6, 40), (7, 40)]
#guard (prog.mx5.map Tab.toList).toOption == some [(0, 5), (1, 5), (2, 5), (3, 5), (4, 7), (5, 5), (6, 5), (7, 5)]
#guard (prog.mn5.map Tab.toList).toOption == some [(0, 5), (1, 40), (2, 5), (3, 40), (4, 5), (5, 40), (6, 40), (7, 3)]
#guard (prog.vpl.map Tab.toList).toOption == some [(0, 7), (1, 40), (2, 40), (3, 40), (4, 8), (5, 40), (6, 40), (7, 40)]
#guard (prog.vmi.map Tab.toList).toOption == some [(0, 3), (1, 40), (2, 40), (3, 40), (4, 6), (5, 40), (6, 40), (7, 40)]
#guard (prog.wmx.map Tab.toList).toOption == (prog.mx.map Tab.toList).toOption
#guard (prog.wmn.map Tab.toList).toOption == (prog.mn.map Tab.toList).toOption
#guard (prog.wmx5.map Tab.toList).toOption == (prog.mx5.map Tab.toList).toOption
#guard (prog.wmn5.map Tab.toList).toOption == (prog.mn5.map Tab.toList).toOption
#guard (prog.vti.map Tab.toList).toOption == some [(0, 10), (1, 40), (2, 40), (3, 40), (4, 7), (5, 40), (6, 40), (7, 40)]
#guard (prog.lmx.map Tab.toList).toOption == some [((), 7)]

end Rel.Lang.TestNullMaxMin
