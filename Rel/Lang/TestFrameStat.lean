module   public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Programs.FrameStatCalc public meta import Rel.Programs.FrameStatCalc @[expose] public section

rel_module

/-! The real-valued statistics of `Rel.Programs.FrameStatCalc` (`avg` `var` `svar` `dev` `sdev` `cov` `scov` `corr`
    `quantile` `genericPercentile` `skewness` `zScore` `valueProportions` `describe`) on integer and `f64` columns,
    against values worked by hand, exact in binary. The `Quant`, `Day` (a date column) and `Flt` (an `f64`
    column, `FltMom` its second moments) rows compile on their own; `TestFrameStatF32` pins the refused cast of
    a mean to `f32`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat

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

-- an integer column: 12/3 = 4; mean square 66/3 = 22, var 22 − 16 = 6, svar 6·3/2 = 9, sdev √9 = 3
def t : Obj.long ⟶ Obj.long := {(0, 1), (1, 4), (2, 7)}
def av : Obj.one ⟶ F := summarize (L t ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) t
def vr : Obj.one ⟶ F := summarize (L t ≫ var (𝟙 : Obj.long ⟶ Obj.long)) t
def sv : Obj.one ⟶ F := summarize (L t ≫ svar (𝟙 : Obj.long ⟶ Obj.long)) t
def sd : Obj.one ⟶ F := summarize (L t ≫ sdev (𝟙 : Obj.long ⟶ Obj.long)) t
-- a = 1 3, b = 3 7: means 2 5, vars 1 4, devs 1 2; mean of ab 12, cov 12 − 10 = 2, scov 2·2/1, corr 2/(1·2)
def a : Obj.long ⟶ Obj.long := {(0, 1), (1, 3)}
def b : Obj.long ⟶ Obj.long := {(0, 3), (1, 7)}
def dv : Obj.one ⟶ F := summarize (L a ≫ dev (𝟙 : Obj.long ⟶ Obj.long)) a
def cv : Obj.one ⟶ F := summarize (L ⟨a, b⟩ ≫ cov (𝟙 : Obj.long ⟶ Obj.long)) a
def scv : Obj.one ⟶ F := summarize (L ⟨a, b⟩ ≫ scov (𝟙 : Obj.long ⟶ Obj.long)) a
def cr : Obj.one ⟶ F := summarize (L ⟨a, b⟩ ≫ corr (𝟙 : Obj.long ⟶ Obj.long)) a
-- 1 4 7: zScore with mean 4, sample std 3; 0 0 5 0 0: skewness 1.5; 1 4 7 symmetric: 0
def zs : Obj.long ⟶ F := zScore (𝟙 : Obj.long ⟶ Obj.long) t
def s5c : Obj.long ⟶ Obj.long := {(0, 0), (1, 0), (2, 5), (3, 0), (4, 0)}
def sk1 : Obj.one ⟶ F := summarize (L s5c ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) s5c
def sk2 : Obj.one ⟶ F := summarize (L t ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) t
-- per group: A holds 1 3 (mean 2, svar 2), B holds 4 6 (mean 5, svar 2)
def gg : Obj.long ⟶ K × Obj.long := {(0, (K.A, 1)), (1, (K.B, 4)), (2, (K.A, 3)), (3, (K.B, 6))}
def ga : Obj.long ⟶ K × F := aggregate (𝟙 : Obj.long ⟶ Obj.long) π₁ (L (gg ≫ π₂) ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) gg
def gv : Obj.long ⟶ K × F := aggregate (𝟙 : Obj.long ⟶ Obj.long) π₁ (L (gg ≫ π₂) ≫ svar (𝟙 : Obj.long ⟶ Obj.long)) gg
-- skewness per group: B holds 1 4 7 (0), A holds 0 0 5 0 0 (1.5)
def gs : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 1)), (1, (K.A, 0)), (2, (K.A, 0)), (3, (K.B, 4)), (4, (K.A, 5)), (5, (K.A, 0)), (6, (K.B, 7)), (7, (K.A, 0))}
def gk2 : Obj.long ⟶ K × F := aggregate (𝟙 : Obj.long ⟶ Obj.long) π₁ (L (gs ≫ π₂) ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) gs
-- one row: mean 7, var 0; svar 0·(1/0) is NaN, no row; describe's std null; zScore none
def one : Obj.long ⟶ Obj.long := {(0, 7)}
def o1 : Obj.one ⟶ F := summarize (L one ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) one
def o2 : Obj.one ⟶ F := summarize (L one ≫ var (𝟙 : Obj.long ⟶ Obj.long)) one
def o3 : Obj.one ⟶ F := summarize (L one ≫ svar (𝟙 : Obj.long ⟶ Obj.long)) one
def o4 : Obj.long ⟶ F := zScore (𝟙 : Obj.long ⟶ Obj.long) one
def o5 : Obj.one ⟶ Obj.long × (F × ((Obj.one + F) × (Obj.long × Obj.long))) := describe (𝟙 : Obj.long ⟶ Obj.long) one
-- no rows: no answer (a `describe` of `⊥` has no universe to run on; dropped)
def z0 : Obj.one ⟶ F := summarize (L (⊥ : Obj.long ⟶ Obj.long) ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) (⊥ : Obj.long ⟶ Obj.long)
-- count 3, mean 4, sample std 3, min 1, max 7
def ds : Obj.one ⟶ Obj.long × (F × ((Obj.one + F) × (Obj.long × Obj.long))) := describe (𝟙 : Obj.long ⟶ Obj.long) t
-- A at 0 2 3, B at 1: 3/4, 1/4
def k : Obj.long ⟶ K := {(0, K.A), (1, K.B), (2, K.A), (3, K.A)}
def vp : Obj.long ⟶ K × F := valueProportions (𝟙 : Obj.long ⟶ Obj.long) 𝟙 k

/-! Values that leave a bounded object when cubed (7³, 40³): the statistics compute in `F`. -/
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
def bt : Obj.long ⟶ N := {(0, 7), (1, 1), (2, 4)}
-- sorted 1 4 7: p = 0.75 gives h = 1.5, (4 + 7)/2 = 5.5; ⌊h⌋ = 1: 4; skewness 0; zScore (x − 4)/3
def bq : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.75)} bt
def bgp : Obj.one ⟶ N := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.75)} bt
def bsk : Obj.one ⟶ F := summarize (L bt ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) bt
def bzs : Obj.long ⟶ F := zScore (𝟙 : Obj.long ⟶ Obj.long) bt
-- 40 0 0 0 0: μ = 8, m2 = 256, m3 = 6144, 6144/16³ = 1.5
def bs5 : Obj.long ⟶ N := {(0, 40), (1, 0), (2, 0), (3, 0), (4, 0)}
def bsk5 : Obj.one ⟶ F := summarize (L bs5 ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) bs5

#rel_compile prog

#guard (prog.s1.map Tab.toList).toOption == some [((), 3.75)]
#guard (prog.s2.map Tab.toList).toOption == some [((), 6.3125)]
#guard (prog.s3.map Tab.toList).toOption == some [((), 0.5)]
#guard (prog.s4.map Tab.toList).toOption == some []
#guard (prog.s5.map Tab.toList).toOption == some [((), 8.0)]
#guard (prog.cnt.map Tab.toList).toOption == some [((), 3.0)]
#guard (prog.ag.map Tab.toList).toOption == some [(0, (K.A, 3.5)), (1, (K.B, 0.25))]
#guard (prog.sb.map Tab.toList).toOption == some [(0, 1.5), (1, 0.25), (2, 3.5)]
#guard (prog.av.map Tab.toList).toOption == some [((), 4.0)]
#guard (prog.vr.map Tab.toList).toOption == some [((), 6.0)]
#guard (prog.sv.map Tab.toList).toOption == some [((), 9.0)]
#guard (prog.sd.map Tab.toList).toOption == some [((), 3.0)]
#guard (prog.dv.map Tab.toList).toOption == some [((), 1.0)]
#guard (prog.cv.map Tab.toList).toOption == some [((), 2.0)]
#guard (prog.scv.map Tab.toList).toOption == some [((), 4.0)]
#guard (prog.cr.map Tab.toList).toOption == some [((), 1.0)]
#guard (prog.zs.map Tab.toList).toOption == some [(0, -1.0), (1, 0.0), (2, 1.0)]
#guard (prog.sk1.map Tab.toList).toOption == some [((), 1.5)]
#guard (prog.sk2.map Tab.toList).toOption == some [((), 0.0)]
#guard (prog.ga.map Tab.toList).toOption == some [(0, (K.A, 2.0)), (1, (K.B, 5.0))]
#guard (prog.gv.map Tab.toList).toOption == some [(0, (K.A, 2.0)), (1, (K.B, 2.0))]
#guard (prog.gk2.map Tab.toList).toOption == some [(0, (K.B, 0.0)), (1, (K.A, 1.5))]
#guard (prog.o1.map Tab.toList).toOption == some [((), 7.0)]
#guard (prog.o2.map Tab.toList).toOption == some [((), 0.0)]
#guard (prog.o3.map Tab.toList).toOption == some []
#guard (prog.o4.map Tab.toList).toOption == some []
#guard (prog.o5.map Tab.toList).toOption == some [((), (1, (7.0, (.inl (), (7, 7)))))]
#guard (prog.z0.map Tab.toList).toOption == some []
#guard (prog.ds.map Tab.toList).toOption == some [((), (3, (4.0, (.inr 3.0, (1, 7)))))]
#guard (prog.vp.map Tab.toList).toOption == some [(0, (K.A, 0.75)), (1, (K.B, 0.25))]

/-! `quantile` (linear interpolation) and `genericPercentile` (the sorted row at `⌊h⌋`), `h = p·(n−1)`. -/
namespace Quant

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

#guard (prog.bq.map Tab.toList).toOption == some [((), 5.5)]
#guard (prog.bgp.map Tab.toList).toOption == some [((), 4)]
#guard (prog.bsk.map Tab.toList).toOption == some [((), 0.0)]
#guard (prog.bzs.map Tab.toList).toOption == some [(0, 1.0), (1, -1.0), (2, 0.0)]
#guard (prog.bsk5.map Tab.toList).toOption == some [((), 1.5)]

/-! A date column (days since 1970-01-01): sorted 2021.12.29 (18990) 2022.01.08 (19000) 2022.01.13 (19005);
    p = 0.5 gives h = 1, p = 1 the last. -/
namespace Day

abbrev D : Obj := .atom .date
def dd : Obj.long ⟶ D := {(0, 19000), (1, 19005), (2, 18990)}
def d5 : Obj.one ⟶ D := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} dd
def d1 : Obj.one ⟶ D := genericPercentile (𝟙 : Obj.long ⟶ Obj.long) {((), 1.0)} dd

#rel_compile prog

#guard (prog.d5.map Tab.toList).toOption == some [((), 19000)]
#guard (prog.d1.map Tab.toList).toOption == some [((), 19005)]

end Day

/-! An `f64` column: 0.5 2 3.5, mean 2; 2.5 0.5 3.5 1 sorts to 0.5 1 2.5 3.5: p = 0.5, h = 1.5: (1 + 2.5)/2 = 1.75;
    p = 0.25, h = 0.75: 0.5 + 0.75·0.5 = 0.875; q's left fold: 1 + 1e16 = 1e16 (the tie rounds to the even 1e16),
    1e16 − 1e16 = 0, so the mean of 1 1e16 −1e16 is 0/3, where the exact mean is 1/3. -/
namespace Flt

def fg : Obj.long ⟶ F := {(0, 0.5), (1, 2.0), (2, 3.5)}
def fav : Obj.one ⟶ F := summarize (L fg ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) fg
def fm4 : Obj.long ⟶ F := {(0, 2.5), (1, 0.5), (2, 3.5), (3, 1.0)}
def fq2 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.5)} fm4
def fq1 : Obj.one ⟶ F := quantile (𝟙 : Obj.long ⟶ Obj.long) {((), 0.25)} fm4
def fe : Obj.long ⟶ F := {(0, 1.0), (1, 1e16), (2, -1e16)}
def fae : Obj.one ⟶ F := summarize (L fe ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) fe

#rel_compile prog

#guard (prog.fav.map Tab.toList).toOption == some [((), 2.0)]
#guard (prog.fq2.map Tab.toList).toOption == some [((), 1.75)]
#guard (prog.fq1.map Tab.toList).toOption == some [((), 0.875)]
#guard (prog.fae.map Tab.toList).toOption == some [((), 0.0)]

end Flt

/-! The second moments at an `f64` column, the cast to `F` the identity: 0.5 2 3.5, mean 2; mean square
    (0.25 + 4 + 12.25)/3 = 5.5, var 5.5 − 4 = 1.5, svar 1.5·3/2 = 2.25, sdev 1.5. -/
namespace FltMom

def mf : Obj.long ⟶ F := {(0, 0.5), (1, 2.0), (2, 3.5)}
def mv : Obj.one ⟶ F := summarize (L mf ≫ var (𝟙 : Obj.long ⟶ Obj.long)) mf
def msv : Obj.one ⟶ F := summarize (L mf ≫ svar (𝟙 : Obj.long ⟶ Obj.long)) mf
def msd : Obj.one ⟶ F := summarize (L mf ≫ sdev (𝟙 : Obj.long ⟶ Obj.long)) mf
-- (x − 2)/1.5
def mz : Obj.long ⟶ F := zScore (𝟙 : Obj.long ⟶ Obj.long) mf
-- count 3, mean 2, sample std 1.5, min 0.5, max 3.5
def md : Obj.one ⟶ Obj.long × (F × ((Obj.one + F) × (F × F))) := describe (𝟙 : Obj.long ⟶ Obj.long) mf
-- symmetric: E[x³] = (0.125 + 8 + 42.875)/3 = 17 = 2·(3·1.5 + 4), so 0
def msk : Obj.one ⟶ F := summarize (L mf ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) mf
-- 0 0 2.5 0 0: μ = 0.5, var 1.25 − 0.25 = 1, E[x³] = 3.125, m3 = 3.125 − 0.5·3.25 = 1.5
def m5 : Obj.long ⟶ F := {(0, 0.0), (1, 0.0), (2, 2.5), (3, 0.0), (4, 0.0)}
def msk5 : Obj.one ⟶ F := summarize (L m5 ≫ skewness (𝟙 : Obj.long ⟶ Obj.long)) m5
-- a = 0.5 1.5, b = 2a: E[ab] = 2.5, cov 2.5 − 1·2 = 0.5, devs 0.5 1, corr 1
def ma : Obj.long ⟶ F := {(0, 0.5), (1, 1.5)}
def mb : Obj.long ⟶ F := {(0, 1.0), (1, 3.0)}
def mcv : Obj.one ⟶ F := summarize (L ⟨ma, mb⟩ ≫ cov (𝟙 : Obj.long ⟶ Obj.long)) ma
def mcr : Obj.one ⟶ F := summarize (L ⟨ma, mb⟩ ≫ corr (𝟙 : Obj.long ⟶ Obj.long)) ma

#rel_compile prog

#guard (prog.mv.map Tab.toList).toOption == some [((), 1.5)]
#guard (prog.msv.map Tab.toList).toOption == some [((), 2.25)]
#guard (prog.msd.map Tab.toList).toOption == some [((), 1.5)]
#guard (prog.mz.map Tab.toList).toOption == some [(0, -1.0), (1, 0.0), (2, 1.0)]
#guard (prog.md.map Tab.toList).toOption == some [((), (3, (2.0, (.inr 1.5, (0.5, 3.5)))))]
#guard (prog.msk.map Tab.toList).toOption == some [((), 0.0)]
#guard (prog.msk5.map Tab.toList).toOption == some [((), 1.5)]
#guard (prog.mcv.map Tab.toList).toOption == some [((), 0.5)]
#guard (prog.mcr.map Tab.toList).toOption == some [((), 1.0)]

end FltMom

end Rel.Lang.TestFrameStat

/-! The mean at an `f32` object: `avg` computes in `F = f64`, and `$` from `f64` to `f32` is refused at elaboration
    (rel-architecture §4 `$`), as not every `f64` value is a `f32` value. Its own namespace, so `#rel_compile` builds
    this row alone. -/
namespace Rel.Lang.TestFrameStatF32

abbrev H : Obj := .atom .f32
-- the mean of 1 4 7 is 4
def c : Obj.long ⟶ Obj.long := {(0, 1), (1, 4), (2, 7)}
def m : Obj.one ⟶ H := summarize (L c ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) c ≫ Row.«$»

/--
error: #rel_compile: `Rel.Lang.TestFrameStatF32.m`: $ from F (f64) to H (f32): not every f64 value is a f32 value, and $ keeps a number's value
-/
#guard_msgs in
#rel_compile prog

end Rel.Lang.TestFrameStatF32
