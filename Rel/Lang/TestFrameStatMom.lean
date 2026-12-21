module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat
namespace Mom

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1

def t : Obj.long ⟶ Obj.long := {(0, 1), (1, 4), (2, 7)}
def one : Obj.long ⟶ Obj.long := {(0, 7)}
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
-- a null skipped (owner decision O): 1 0N 3 has count 2, mean 2, var 1, sample std √2, min 1, max 3; a pair holding it dropped from cov
def tn : Obj.long ⟶ Obj.long := {(0, 1), (1, -9223372036854775808), (2, 3)}
def bn : Obj.long ⟶ Obj.long := {(0, 3), (1, 5), (2, 7)}
def avn : Obj.one ⟶ F := summarize (L tn ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) tn
def vrn : Obj.one ⟶ F := summarize (L tn ≫ var (𝟙 : Obj.long ⟶ Obj.long)) tn
def cvn : Obj.one ⟶ F := summarize (L ⟨tn, bn⟩ ≫ cov (𝟙 : Obj.long ⟶ Obj.long)) tn
def dsn : Obj.one ⟶ Obj.long × (F × ((Obj.one + F) × (Obj.long × Obj.long))) := describe (𝟙 : Obj.long ⟶ Obj.long) tn
-- all null: no mean (0/0), no min
def an : Obj.long ⟶ Obj.long := {(0, -9223372036854775808)}
def avA : Obj.one ⟶ F := summarize (L an ≫ avg (𝟙 : Obj.long ⟶ Obj.long)) an

#rel_compile prog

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
#guard (prog.avn.map Tab.toList).toOption == some [((), 2.0)]
#guard (prog.vrn.map Tab.toList).toOption == some [((), 1.0)]
#guard (prog.cvn.map Tab.toList).toOption == some [((), 2.0)]
#guard (prog.dsn.map Tab.toList).toOption == some [((), (2, (2.0, (.inr 1.4142135623730951, (1, 3)))))]
#guard (prog.avA.map Tab.toList).toOption == some []

end Mom

end Rel.Lang.TestFrameStat
