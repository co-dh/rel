module   public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Programs.FrameRandCalc public meta import Rel.Programs.FrameRandCalc @[expose] public section

rel_module

/-! The random source of the frame library (`Rel.Programs.FrameRandCalc`, dataframe F8), against splitmix64 worked by
    hand. Keys `A … H` are coded `0 … 7`, groups `u v` `0 1`. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameRandCalc Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameRand

def g : Obj.long ⟶ Obj.long := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (5, 1), (6, 1), (7, 1)}
def x : Obj.long ⟶ Obj.long := {(0, 0), (1, 1), (2, 2)}
def y : Obj.long ⟶ Obj.long := {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7)}
def s0 : Obj.one ⟶ Obj.long := {((), 0)}
def s42 : Obj.one ⟶ Obj.long := {((), 42)}
def two : Obj.one ⟶ Obj.long := {((), 2)}

def r0 : Obj.long ⟶ Obj.long := rand s0 x
def sh0 : Obj.long ⟶ Obj.long := shuffle (𝟙 : Obj.long ⟶ Obj.long) s0 x
def sp0 : Obj.long ⟶ Obj.long := sample (𝟙 : Obj.long ⟶ Obj.long) s0 two x
def r42 : Obj.long ⟶ Obj.long := rand s42 x
-- `Take(n, mkRandom(s))` of the old file: `mkRandom` has no domain, so `#rel_compile` runs it bounded by `y`'s rows
def m0 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) two (Row.dom y ≫ mkRandom s0)
def m42 : Obj.long ⟶ Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) two (Row.dom y ≫ mkRandom s42)
def ss0 : Obj.long ⟶ Obj.long := stratifiedSample (𝟙 : Obj.long ⟶ Obj.long) s0 two g y
def ss42 : Obj.long ⟶ Obj.long := stratifiedSample (𝟙 : Obj.long ⟶ Obj.long) s42 two g y
def ssu : Obj.long ⟶ Obj.long :=
  stratifiedSample (𝟙 : Obj.long ⟶ Obj.long) s0 two ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) x
def half : Obj.one ⟶ F := {((), 0.5)}
def rs : Obj.long ⟶ Obj.long := randomSplit s42 half y
def rr : Obj.long ⟶ Obj.long := randomRest s42 half y
def rc : Obj.one ⟶ Obj.long := count (𝟙 : Obj.long ⟶ Obj.long) (randomSplit s42 half y)
def kf : Obj.long ⟶ Obj.long := kFolds s42 {((), 3)} y

#rel_compile prog

-- seed 0: splitmix64's first three outputs halved
#guard (prog.r0.map Tab.toList).toOption ==
  some [(0, 8147104208329303767), (1, 3980143261097177850), (2, 243808509735772839)]
#guard (prog.sh0.map Tab.toList).toOption == some [(0, 2), (1, 1), (2, 0)]
#guard (prog.sp0.map Tab.toList).toOption == some [(0, 2), (1, 1)]
-- same seed, same answer: the draws at seed 42 are those at seed 0 shifted by 42 counters
#guard (prog.r42.map Tab.toList).toOption ==
  some [(0, 283244664701664340), (1, 675551852842775707), (2, 7350826267122727452)]
-- the stream's first two draws: splitmix64 at counters 0, 1 and at 42, 43
#guard (prog.m0.map Tab.toList).toOption == some [(0, 8147104208329303767), (1, 3980143261097177850)]
#guard (prog.m42.map Tab.toList).toOption == some [(0, 283244664701664340), (1, 675551852842775707)]
-- groups u = A…D, v = E…H; seed 0 shuffles `y` to C E G F B H A D, so the first two of u are C B, of v E G;
-- seed 42 to A B H E F G C D: A B of u, H E of v
#guard (prog.ss0.map Tab.toList).toOption == some [(0, 2), (1, 4), (2, 6), (3, 1)]
#guard (prog.ss42.map Tab.toList).toOption == some [(0, 0), (1, 1), (2, 7), (3, 4)]
-- one group: `sample`
#guard (do pure ((← prog.ssu.map Tab.toList) == (← prog.sp0.map Tab.toList))).toOption == some true
-- seed 42 at p = 0.5: the draws of C, D are at least 2^62
#guard (prog.rs.map Tab.toList).toOption == some [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7)]
#guard (prog.rr.map Tab.toList).toOption == some [(2, 2), (3, 3)]
#guard (prog.rc.map Tab.toList).toOption == some [((), 6)]
#guard (prog.kf.map Tab.toList).toOption == some [(0, 1), (1, 1), (2, 0), (3, 0), (4, 0), (5, 1), (6, 1), (7, 2)]

end Rel.Lang.TestFrameRand
