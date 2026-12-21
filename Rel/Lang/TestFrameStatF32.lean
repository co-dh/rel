module public import Rel.Programs.FrameStatCalc.Compile public meta import Rel.Programs.FrameStatCalc.Compile @[expose] public section

set_option rel_compile.plan true

rel_module

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameStatCalc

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
