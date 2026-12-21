module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

/-! An `f64` column: 0.5 2 3.5, mean 2; 2.5 0.5 3.5 1 sorts to 0.5 1 2.5 3.5: p = 0.5, h = 1.5: (1 + 2.5)/2 = 1.75;
    p = 0.25, h = 0.75: 0.5 + 0.75·0.5 = 0.875; q's left fold: 1 + 1e16 = 1e16 (the tie rounds to the even 1e16),
    1e16 − 1e16 = 0, so the mean of 1 1e16 −1e16 is 0/3, where the exact mean is 1/3. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameStat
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

end Rel.Lang.TestFrameStat
