module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

/-! `quantile` (linear interpolation) and `genericPercentile` (the sorted row at `⌊h⌋`), `h = p·(n−1)`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat
namespace Quant

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1

def f : Obj.long ⟶ F := {(0, 1.5), (1, 0.25), (2, 2.0)}
def t : Obj.long ⟶ Obj.long := {(0, 1), (1, 4), (2, 7)}
def one : Obj.long ⟶ Obj.long := {(0, 7)}

-- the median is p = 0.5: odd, h = 1, row 1 of 1 4 7 is 4; even, 5 2 8 1 sorts to 1 2 5 8, h = 1.5: (2 + 5)/2
def m4 : Obj.long ⟶ Obj.long := {(0, 5), (1, 2), (2, 8), (3, 1)}
def q5 : Obj.long ⟶ Obj.long := {(0, 9), (1, 3), (2, 0), (3, 6), (4, 12)}
def kk : Obj.long ⟶ K := {(0, K.B), (1, K.A), (2, K.B)}
def q1 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} t
def q2 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} m4
-- p = 0, 1: the ends; 1 2 5 8 at p = 0.25: h = 0.75, 1 + 0.75·(2 − 1) = 1.75
def q3 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.0)} m4
def q4 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 1.0)} m4
def q6 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.25)} m4
-- 0 3 6 9 12: p = 0.25 gives h = 1 exactly, 3; p = 0.375, h = 1.5: 4.5; p outside [0, 1]: no answer
def q7 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.25)} q5
def q8 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.375)} q5
def q9 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 1.5)} q5
def qo : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} one
-- no interpolation: 1 4 7 at 0.5: 4; 1 2 5 8 at 0.5: h = 1.5, row 1 is 2; 0.75: h = 2.25, 5; 0, 1: the ends
def g1 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} t
def g2 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} m4
def g3 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.75)} m4
def g4 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.0)} m4
def g5 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 1.0)} m4
def g6 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.375)} q5
def g7 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 1.5)} q5
def g8 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), -0.25)} q5
def g9 : Obj.one ⟶ Obj.long := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.0)} (⊥ : Obj.long ⟶ Obj.long)
-- an `f64` column: 0.25 1.5 2 at h = 1; a column at `K`, B A B sorts to A B B: p = 0 gives A, 0.5 gives B
def gf : Obj.one ⟶ F := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} f
def gka : Obj.one ⟶ K := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.0)} kk
def gkb : Obj.one ⟶ K := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} kk

#rel_compile prog

#guard (prog.q1.map Tab.toList).toOption == some [((), 4.0)]
#guard (prog.q2.map Tab.toList).toOption == some [((), 3.5)]
#guard (prog.q3.map Tab.toList).toOption == some [((), 1.0)]
#guard (prog.q4.map Tab.toList).toOption == some [((), 8.0)]
#guard (prog.q6.map Tab.toList).toOption == some [((), 1.75)]
#guard (prog.q7.map Tab.toList).toOption == some [((), 3.0)]
#guard (prog.q8.map Tab.toList).toOption == some [((), 4.5)]
#guard (prog.q9.map Tab.toList).toOption == some []
#guard (prog.qo.map Tab.toList).toOption == some [((), 7.0)]
#guard (prog.g1.map Tab.toList).toOption == some [((), 4)]
#guard (prog.g2.map Tab.toList).toOption == some [((), 2)]
#guard (prog.g3.map Tab.toList).toOption == some [((), 5)]
#guard (prog.g4.map Tab.toList).toOption == some [((), 1)]
#guard (prog.g5.map Tab.toList).toOption == some [((), 8)]
#guard (prog.g6.map Tab.toList).toOption == some [((), 3)]
#guard (prog.g7.map Tab.toList).toOption == some []
#guard (prog.g8.map Tab.toList).toOption == some []
#guard (prog.g9.map Tab.toList).toOption == some []
#guard (prog.gf.map Tab.toList).toOption == some [((), 1.5)]
#guard (prog.gka.map Tab.toList).toOption == some [((), K.A)]
#guard (prog.gkb.map Tab.toList).toOption == some [((), K.B)]


end Quant

end Rel.Lang.TestFrameStat
