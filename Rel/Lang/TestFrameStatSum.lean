module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat
namespace Sum

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1

def f : Obj.long ⟶ F := {(0, 1.5), (1, 0.25), (2, 2.0)}
def w1 : Obj.long ⟶ F := {(0, 0.5)}
def v : Obj.long ⟶ Obj.long := {(0, 5), (1, 3)}
def x : Obj.long ⟶ K × F := {(0, (K.A, 1.5)), (1, (K.B, 0.25)), (2, (K.A, 2.0))}
def gk : Obj.long ⟶ K := {(0, K.A), (1, K.B), (2, K.A)}
-- 1.5 + 0.25 + 2 = 3.75; squares 2.25 + 0.0625 + 4 = 6.3125
def s1 : Obj.one ⟶ F := summarize (L f ≫ ⦇{((), 0)}, plus⦈ʳ) f
def s2 : Obj.one ⟶ F := summarize (L (f ≫ ⟨𝟙, 𝟙⟩ ≫ Row.times) ≫ ⦇{((), 0)}, plus⦈ʳ) f
-- one row: its value; no rows: `summarize` has no point to answer at
def s3 : Obj.one ⟶ F := summarize (L w1 ≫ ⦇{((), 0)}, plus⦈ʳ) w1
def s4 : Obj.one ⟶ F := summarize (L (⊥ : Obj.long ⟶ F) ≫ ⦇{((), 0)}, plus⦈ʳ) (⊥ : Obj.long ⟶ F)
-- integers 5 3 cast to `f64`: 8; the count of `f` cast: 3
def s5 : Obj.one ⟶ F := summarize (L (v ≫ (Row.«$» : Obj.long ⟶ F)) ≫ ⦇{((), 0)}, plus⦈ʳ) v
def cnt : Obj.one ⟶ F := count (𝟙 : Obj.long ⟶ Obj.long) f ≫ Row.«$»
-- groups A (rows 0, 2) and B (row 1): 1.5 + 2 = 3.5, 0.25; per group prefix sums A 1.5, 3.5; B 0.25
def ag : Obj.long ⟶ K × F := aggregate (𝟙 : Obj.long ⟶ Obj.long) π₁ (L (x ≫ π₂) ≫ ⦇{((), 0)}, plus⦈ʳ) x
def sb : Obj.long ⟶ F := sumsBy gk f

#rel_compile prog

#guard (prog.s1.map Tab.toList).toOption == some [((), 3.75)]
#guard (prog.s2.map Tab.toList).toOption == some [((), 6.3125)]
#guard (prog.s3.map Tab.toList).toOption == some [((), 0.5)]
#guard (prog.s4.map Tab.toList).toOption == some []
#guard (prog.s5.map Tab.toList).toOption == some [((), 8.0)]
#guard (prog.cnt.map Tab.toList).toOption == some [((), 3.0)]
#guard (prog.ag.map Tab.toList).toOption == some [(0, (K.A, 3.5)), (1, (K.B, 0.25))]
#guard (prog.sb.map Tab.toList).toOption == some [(0, 1.5), (1, 0.25), (2, 3.5)]

end Sum

end Rel.Lang.TestFrameStat
