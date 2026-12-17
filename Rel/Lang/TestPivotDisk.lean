import Rel.Programs.FrameJoinCalc

rel_module

/-! The wide pivot (`doc/dataframe-design.zh.typ` F1) over the declared `S = {a,b}`: one column per element, the
    product `⟨w ∈ S ↦ pivotCol(…, w, …)⟩` written out as `pivotWide`'s pair. The rows of `TestFrameNull`'s `pw`:
    (A,a) 1+4, (B,a) 2, (A,b) 3, (C,b) 5; keys in first-occurrence order A B C, null as 0. The products generated over
    a column on disk (`obj V from`) stay in `TestPivotDiskText`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Rel.Lang.TestPivotDisk

/-- `{A,B,C}` -/
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
/-- `{a,b}` -/
abbrev S : Obj := Obj.long
def S.U : S ⟶ S := range 0 1
abbrev S.a : S.El := 0
abbrev S.b : S.El := 1
abbrev N : Obj := Obj.long

def t3 : Obj.long ⟶ K × (S × N) :=
  {(0, (K.A, (S.a, 1))), (1, (K.B, (S.a, 2))), (2, (K.A, (S.b, 3))), (3, (K.A, (S.a, 4))), (4, (K.C, (S.b, 5)))}
def sa : Obj.one ⟶ S := {((), S.a)}
def sb : Obj.one ⟶ S := {((), S.b)}
def zero : Obj.one ⟶ N := {((), 0)}
/-- key `π₁`, column value `π₂ ≫ π₁`, the sum of the `N`s of each (key, value); a null cell read as 0 -/
def pw : Obj.long ⟶ K × (N × N) :=
  pivotWide (𝟙 : Obj.long ⟶ Obj.long) π₁ (π₂ ≫ π₁) sa sb (L (t3 ≫ π₂ ≫ π₂) ≫ sum) t3 ≫
    pair π₁ (pair (π₂ ≫ π₁ ≫ [zero, 𝟙]) (π₂ ≫ π₂ ≫ [zero, 𝟙]))

/--
warning: #rel_compile: no `Rel.Lang.TestPivotDisk.pw.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom, Rel.Lang.atOn, Rel.Obj.arr, Rel.Lang.sumAt]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.pw.map Tab.toList).toOption == some [(0, (K.A, (5, 3))), (1, (K.B, (2, 0))), (2, (K.C, (0, 5)))]

end Rel.Lang.TestPivotDisk
