module   public import Rel.Programs.FrameGroupCalc public meta import Rel.Programs.FrameGroupCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! One `#guard` per row of `Rel.Programs.FrameGroupCalc` that no theorem describes (`doc/rel-lean-subset.zh.typ` E4),
    on the fixture of `TestFrameCols` (keys `A B C` coded `0 1 2`), against rows worked by hand. Its own module,
    because one `#rel_compile` of the library and its fixtures runs past a declaration's heartbeats. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc

namespace Rel.Programs.FrameGroupCalcTest

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2

/-- `k = B A B C A C B A`, `v = 5 3 5 1 7 2 1 3`. -/
def x : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
def fo : Obj.long ⟶ Obj.long := firstOcc (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₁)
def gr : Obj.long ⟶ Obj.long := group (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₁)
def di : Obj.long ⟶ K × Obj.long := distinct (𝟙 : Obj.long ⟶ Obj.long) x
def ag : Obj.long ⟶ K × Obj.long := aggregate (𝟙 : Obj.long ⟶ Obj.long) π₁ (L (x ≫ π₂) ≫ sum) x
def vc : Obj.long ⟶ K × Obj.long := valueCounts (𝟙 : Obj.long ⟶ Obj.long) π₁ x
def cd : Obj.one ⟶ Obj.long := countDistinct (𝟙 : Obj.long ⟶ Obj.long) x

#rel_compile prog

#guard (prog.fo.map Tab.toList).toOption == some [(0, 0), (1, 1), (2, 3)]
#guard (prog.gr.map Tab.toList).toOption == some [(0, 0), (0, 2), (0, 6), (1, 1), (1, 4), (1, 7), (2, 3), (2, 5)]
-- rows 2 and 7 repeat rows 0 and 1
#guard (prog.di.map Tab.toList).toOption ==
  some [(0, K.B, 5), (1, K.A, 3), (2, K.C, 1), (3, K.A, 7), (4, K.C, 2), (5, K.B, 1)]
-- sum per group: B 5+5+1, A 3+7+3, C 1+2
#guard (prog.ag.map Tab.toList).toOption == some [(0, K.B, 11), (1, K.A, 13), (2, K.C, 3)]
#guard (prog.vc.map Tab.toList).toOption == some [(0, K.B, 3), (1, K.A, 3), (2, K.C, 2)]
#guard (prog.cd.map Tab.toList).toOption == some [((), 6)]
