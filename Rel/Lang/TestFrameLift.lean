module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The function lifts of `Rel.Programs.FrameCalc` on the fixture of `TestFrameCols`: each element function is a
    definition here, passed to `lift`, `lift2`, `apply`, `bind`, `nullLift`, `nullLift2` as a relation; a null is
    read back as 40; expected rows worked by hand. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Lang.TestFrameLift

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2

/-- `k = B A B C A C B A`, `v = 5 3 5 1 7 2 1 3`. -/
def x : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
/-- `v > 2`: `max(v, 3) = v` -/
def big : Obj.long ⟶ Obj.long := Row.dom (pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 3)} : Obj.one ⟶ Obj.long)) ≫ Row.max ⊓ 𝟙)
/-- the user's element functions: `2n`, `max(n, m)`, `a + 2b`, and `n` below 6 or else the null -/
def dbl : Obj.long ⟶ Obj.long := pair 𝟙 𝟙 ≫ plus
def atLeast (m : Obj.one ⟶ Obj.long) : Obj.long ⟶ Obj.long := pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ m) ≫ Row.max
def wsum : Obj.long × Obj.long ⟶ Obj.long := pair π₁ (π₂ ≫ dbl) ≫ plus
def low : Obj.long ⟶ Obj.one + Obj.long := tot (Row.dom («<» (𝟙 : Obj.long ⟶ Obj.long) ≫ ({(6, ())} : Obj.long ⟶ Obj.one)))
def l1 : Obj.long ⟶ Obj.long := x ≫ lift dbl π₂
def l2 : Obj.long ⟶ Obj.long := x ≫ lift (atLeast ({((), 3)} : Obj.one ⟶ Obj.long)) π₂
def l3 : Obj.long ⟶ Obj.long := x ≫ lift (big) π₂
def y : Obj.long ⟶ Obj.long × Obj.long := {(0, (1, 2)), (1, (3, 0)), (2, (4, 5))}
def l4 : Obj.long ⟶ Obj.long := y ≫ lift2 wsum π₁ π₂
def ap : Obj.long ⟶ Obj.long × K := apply dbl π₂ π₁ x
/-- nullable `nc`: 5 · 5 · 7 · · 3; `n2`: · · 4 · · · · 1 -/
def nc : Obj.long ⟶ Obj.one + Obj.long := Row.dom x ≫ tot ({(0, 5), (2, 5), (4, 7), (7, 3)} : Obj.long ⟶ Obj.long)
def n2 : Obj.long ⟶ Obj.one + Obj.long := Row.dom x ≫ tot ({(2, 4), (7, 1)} : Obj.long ⟶ Obj.long)
def nl : Obj.long ⟶ Obj.long := nullLift dbl nc ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def bi : Obj.long ⟶ Obj.long := Rel.Programs.FrameCalc.bind low nc ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def nl2 : Obj.long ⟶ Obj.long := nullLift2 wsum nc n2 ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]

#rel_compile prog

#guard (prog.l1.map Tab.toList).toOption == some [(0, 10), (1, 6), (2, 10), (3, 2), (4, 14), (5, 4), (6, 2), (7, 6)]
#guard (prog.l2.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 5), (3, 3), (4, 7), (5, 3), (6, 3), (7, 3)]
#guard (prog.l3.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 5), (4, 7), (7, 3)]
#guard (prog.l4.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 14)]
#guard (prog.ap.map Tab.toList).toOption == some [(0, 10, K.B), (1, 6, K.A), (2, 10, K.B), (3, 2, K.C), (4, 14, K.A), (5, 4, K.C), (6, 2, K.B), (7, 6, K.A)]
#guard (prog.nl.map Tab.toList).toOption == some [(0, 10), (1, 40), (2, 10), (3, 40), (4, 14), (5, 40), (6, 40), (7, 6)]
#guard (prog.bi.map Tab.toList).toOption == some [(0, 5), (1, 40), (2, 5), (3, 40), (4, 40), (5, 40), (6, 40), (7, 3)]
#guard (prog.nl2.map Tab.toList).toOption == some [(0, 40), (1, 40), (2, 13), (3, 40), (4, 40), (5, 40), (6, 40), (7, 5)]

end Rel.Lang.TestFrameLift
