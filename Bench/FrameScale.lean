module public import Rel.Lang.TestFrameScale.Compile public meta import Rel.Lang.TestFrameScale.Compile @[expose] public section

rel_module

/-! `TestFrameScale`'s pipeline at sizes over what a program may cost the gate (`gateMs`): 10⁴ and 10⁵ rows at the
    unbounded positions, each an application of `TestFrameScale`'s rows to a bigger generator.
    10⁴ rows on the DECLARED position object `M5 = 0…499999` (the old `frameScaleT`). -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
  Rel.Lang.TestFrameScale

namespace Bench.FrameScale

/-! n = 10⁴, T = 100: key `k` sums to `100k + 50·100·99`; the running sum by `cumSum` (`cumAgg`'s m²/2 pairs do not
    fit; measured). -/

def x4 : Obj.long ⟶ Obj.long × Obj.long := frame d4
def cXf4 : Obj.one ⟶ Obj.long := count 𝟙 (xf 𝟙 k50 x4)
def cJ4 : Obj.one ⟶ Obj.long := count 𝟙 (j 𝟙 k50 y x4)
def sJ4 : Obj.one ⟶ Obj.long := jSum 𝟙 k50 y x4
def ag4 : Obj.long ⟶ Obj.long × Obj.long := aggSum 𝟙 k50 x4
def ag4E : Obj.long ⟶ Obj.long × Obj.long := aggE k50 {((), 100)} {((), 495000)}
def t4 : Obj.one ⟶ Obj.long := colSum (Take 𝟙 {((), 5000)} x4)
def dr4 : Obj.one ⟶ Obj.long := colSum (Drop 𝟙 {((), 5000)} x4)
def r4 : Obj.one ⟶ Obj.long := summarize (L (rolling 𝟙 {((), 3)} (L (x4 ≫ π₂) ≫ sum) x4) ≫ sum)
  (rolling 𝟙 {((), 3)} (L (x4 ≫ π₂) ≫ sum) x4)
def cs4 : Obj.long ⟶ Obj.long := cumSum (x4 ≫ π₂)
def cs4E : Obj.long ⟶ Obj.long := triangle d4
def fi4 : Obj.long ⟶ Obj.long := filled x4
def fi4E : Obj.long ⟶ Obj.long := fillsE d4
def aj4 : Obj.one ⟶ Obj.long := ajSum x4
def tk4 : Obj.long ⟶ Obj.long × Obj.long := topK 𝟙 {((), 3)} π₂ x4
def sb4 : Obj.long ⟶ Obj.long × Obj.long := sortBy 𝟙 π₁ x4
def sb4E : Obj.long ⟶ Obj.long × Obj.long := sortE d4 {((), 100)}

/-! n = 10⁴, T = 100 at the DECLARED position object `M5`, holding the largest sum 49T + 50T(T−1) = 499900 and
    1275T = 127500: group `j` is key `j` (keys 0…49 first occur at positions 0…49), `(j, 100j + 495000)`. -/

abbrev M5 : Obj := Obj.long
def M5.U : M5 ⟶ M5 := range 0 499999
def zM5 : Obj.one ⟶ M5 := {((), 0)}
def xM5 : M5 ⟶ M5 × M5 := under zM5 {((), 10000)} ≫ pair (sec Row.mod {((), 100)}) 𝟙
def yM5 : M5 ⟶ M5 × M5 := under zM5 {((), 100)} ≫ pair 𝟙 (succ M5.U)
def cXfM5 : Obj.one ⟶ M5 := count M5.U (xf M5.U (under zM5 {((), 50)}) xM5)
def cJM5 : Obj.one ⟶ M5 := count M5.U (j M5.U (under zM5 {((), 50)}) yM5 xM5)
def sJM5 : Obj.one ⟶ M5 := jSum M5.U (under zM5 {((), 50)}) yM5 xM5
def agM5 : M5 ⟶ M5 × M5 := aggSum M5.U (under zM5 {((), 50)}) xM5
def agM5E : M5 ⟶ M5 × M5 := aggE (under zM5 {((), 50)}) {((), 100)} {((), 495000)}

/-! n = 10⁵, T = 1000: key `k` sums to `1000k + 50·1000·999`; the rows of 10⁴ that finish within 5 s (`aj` takes
    2.4 s here, measured on the old path). -/

def x5 : Obj.long ⟶ Obj.long × Obj.long := frame d5
def cXf5 : Obj.one ⟶ Obj.long := count 𝟙 (xf 𝟙 k50 x5)
def cJ5 : Obj.one ⟶ Obj.long := count 𝟙 (j 𝟙 k50 y x5)
def sJ5 : Obj.one ⟶ Obj.long := jSum 𝟙 k50 y x5
def ag5 : Obj.long ⟶ Obj.long × Obj.long := aggSum 𝟙 k50 x5
def ag5E : Obj.long ⟶ Obj.long × Obj.long := aggE k50 {((), 1000)} {((), 49950000)}
def t5 : Obj.one ⟶ Obj.long := colSum (Take 𝟙 {((), 50000)} x5)
def dr5 : Obj.one ⟶ Obj.long := colSum (Drop 𝟙 {((), 50000)} x5)
def r5 : Obj.one ⟶ Obj.long := summarize (L (rolling 𝟙 {((), 3)} (L (x5 ≫ π₂) ≫ sum) x5) ≫ sum)
  (rolling 𝟙 {((), 3)} (L (x5 ≫ π₂) ≫ sum) x5)
def cs5 : Obj.long ⟶ Obj.long := cumSum (x5 ≫ π₂)
def cs5E : Obj.long ⟶ Obj.long := triangle d5
def fi5 : Obj.long ⟶ Obj.long := filled x5
def fi5E : Obj.long ⟶ Obj.long := fillsE d5
def aj5 : Obj.one ⟶ Obj.long := ajSum x5
def tk5 : Obj.long ⟶ Obj.long × Obj.long := topK 𝟙 {((), 3)} π₂ x5
def sb5 : Obj.long ⟶ Obj.long × Obj.long := sortBy 𝟙 π₁ x5
def sb5E : Obj.long ⟶ Obj.long × Obj.long := sortE d5 {((), 1000)}

/--
error: #rel_compile: no `Bench.FrameScale.M5.U.den`: #rel_compile reify: `Bench.FrameScale.M5.U`: the kernel refuses Bench.FrameScale.M5.U.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Bench.FrameScale.yM5.den`: #rel_compile reify: `Bench.FrameScale.yM5`: the kernel refuses Bench.FrameScale.yM5.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Bench.FrameScale.cXfM5.den`: #rel_compile reify: `Bench.FrameScale.cXfM5`: the kernel refuses Bench.FrameScale.cXfM5.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Bench.FrameScale.cJM5.den`: #rel_compile reify: `Bench.FrameScale.cJM5`: the kernel refuses Bench.FrameScale.cJM5.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Bench.FrameScale.sJM5.den`: #rel_compile reify: `Bench.FrameScale.sJM5`: the kernel refuses Bench.FrameScale.sJM5.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
---
error: #rel_compile: no `Bench.FrameScale.agM5.den`: #rel_compile reify: `Bench.FrameScale.agM5`: the kernel refuses Bench.FrameScale.agM5.src: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#rel_compile prog

#guard (prog.cXf4.map Tab.toList).toOption == some [((), 5000)]
#guard (prog.cJ4.map Tab.toList).toOption == some [((), 5000)]
#guard (prog.sJ4.map Tab.toList).toOption == some [((), 127500)]
#guard (do pure ((← prog.ag4.map Tab.toList).isPerm (← prog.ag4E.map Tab.toList))).toOption == some true
#guard (prog.t4.map Tab.toList).toOption == some [((), 12497500)]
#guard (prog.dr4.map Tab.toList).toOption == some [((), 37497500)]
#guard (prog.r4.map Tab.toList).toOption == some [((), 149955004)]
#guard (do pure ((← prog.cs4.map Tab.toList).isPerm (← prog.cs4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.fi4.map Tab.toList).isPerm (← prog.fi4E.map Tab.toList))).toOption == some true
#guard (prog.aj4.map Tab.toList).toOption == some [((), 49009950)]
#guard (prog.tk4.map Tab.toList).toOption == some [(0, (99, 9999)), (1, (98, 9998)), (2, (97, 9997))]
#guard (do pure ((← prog.sb4.map Tab.toList).isPerm (← prog.sb4E.map Tab.toList))).toOption == some true
#guard (prog.cXfM5.map Tab.toList).toOption == some [((), 5000)]
#guard (prog.cJM5.map Tab.toList).toOption == some [((), 5000)]
#guard (prog.sJM5.map Tab.toList).toOption == some [((), 127500)]
#guard (do pure ((← prog.agM5.map Tab.toList).isPerm (← prog.agM5E.map Tab.toList))).toOption == some true

#guard (prog.cXf5.map Tab.toList).toOption == some [((), 50000)]
#guard (prog.cJ5.map Tab.toList).toOption == some [((), 50000)]
#guard (prog.sJ5.map Tab.toList).toOption == some [((), 1275000)]
#guard (do pure ((← prog.ag5.map Tab.toList).isPerm (← prog.ag5E.map Tab.toList))).toOption == some true
#guard (prog.t5.map Tab.toList).toOption == some [((), 1249975000)]
#guard (prog.dr5.map Tab.toList).toOption == some [((), 3749975000)]
#guard (prog.r5.map Tab.toList).toOption == some [((), 14999550004)]
#guard (do pure ((← prog.cs5.map Tab.toList).isPerm (← prog.cs5E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.fi5.map Tab.toList).isPerm (← prog.fi5E.map Tab.toList))).toOption == some true
#guard (prog.aj5.map Tab.toList).toOption == some [((), 4990054950)]
#guard (prog.tk5.map Tab.toList).toOption == some [(0, (99, 99999)), (1, (98, 99998)), (2, (97, 99997))]
#guard (do pure ((← prog.sb5.map Tab.toList).isPerm (← prog.sb5E.map Tab.toList))).toOption == some true

end Bench.FrameScale
