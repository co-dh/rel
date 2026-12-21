module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

/-! The second moments at an `f64` column, the cast to `F` the identity: 0.5 2 3.5, mean 2; mean square
    (0.25 + 4 + 12.25)/3 = 5.5, var 5.5 − 4 = 1.5, svar 1.5·3/2 = 2.25, sdev 1.5. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat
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
