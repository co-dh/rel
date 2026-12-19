module   public import Rel.Programs.FrameGroupCalc public meta import Rel.Programs.FrameGroupCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The sort and group rows of `Rel.Programs.FrameGroupCalc` beyond `FrameGroupCalcTest`, on the fixture of
    `TestFrameCols` (keys `A B C` coded `0 1 2`), against rows worked by hand: by key A at 1 4 7, B at 0 2 6, C at 3 5;
    descending C B A, ties in position order; by `v` then key (B,1)6 (C,1)3 (C,2)5 (A,3)1 (A,3)7 (B,5)0 (B,5)2 (A,7)4. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc

namespace Rel.Lang.TestFrameGroup

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2

/-- `k = B A B C A C B A`, `v = 5 3 5 1 7 2 1 3`. -/
def x : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
def ia : Obj.long ⟶ Obj.long := iasc (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₁)
def ids : Obj.long ⟶ Obj.long := idesc (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₁)
def sb : Obj.long ⟶ K × Obj.long := sortBy (𝟙 : Obj.long ⟶ Obj.long) π₁ x
def tb : Obj.long ⟶ K × Obj.long := topBy (𝟙 : Obj.long ⟶ Obj.long) ({((), 2)} : Obj.one ⟶ Obj.long) π₁ x
def sd : Obj.long ⟶ K × Obj.long := sortByDesc (𝟙 : Obj.long ⟶ Obj.long) π₁ x
def tk : Obj.long ⟶ K × Obj.long := topK (𝟙 : Obj.long ⟶ Obj.long) ({((), 3)} : Obj.one ⟶ Obj.long) π₂ x
def lo : Obj.long ⟶ Obj.long := lastOcc (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₁)
def fa : Obj.long ⟶ K × Obj.long := aggregate (𝟙 : Obj.long ⟶ Obj.long) π₁ (L (x ≫ π₂) ≫ «at» 0) x
def vc2 : Obj.long ⟶ (K × Obj.long) × Obj.long := aggregate (𝟙 : Obj.long ⟶ Obj.long) (pair π₁ π₂) (length (𝟙 : Obj.long ⟶ Obj.long)) x
def ia2 : Obj.long ⟶ Obj.long := iasc (𝟙 : Obj.long ⟶ Obj.long) (x ≫ pair π₂ π₁)
def sd2 : Obj.long ⟶ K × Obj.long := sortByDesc (𝟙 : Obj.long ⟶ Obj.long) (pair π₂ π₁) x
def co : Obj.long ⟶ K × Obj.long.L := collect (𝟙 : Obj.long ⟶ Obj.long) π₁ π₂ x
def cdk : Obj.one ⟶ Obj.long := countDistinct (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₁)
def cdv : Obj.one ⟶ Obj.long := countDistinct (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₂)
/-- rows 2 and 7 repeat rows 0 and 1 -/
def fox : Obj.long ⟶ Obj.long := firstOcc (𝟙 : Obj.long ⟶ Obj.long) x
def mk : Obj.one ⟶ K := mode (𝟙 : Obj.long ⟶ Obj.long) π₁ x
def mv : Obj.one ⟶ Obj.long := mode (𝟙 : Obj.long ⟶ Obj.long) π₂ x

#rel_compile prog

#guard (prog.ia.map Tab.toList).toOption == some [(0, 1), (1, 4), (2, 7), (3, 0), (4, 2), (5, 6), (6, 3), (7, 5)]
#guard (prog.ids.map Tab.toList).toOption == some [(0, 3), (1, 5), (2, 0), (3, 2), (4, 6), (5, 1), (6, 4), (7, 7)]
#guard (prog.sb.map Tab.toList).toOption == some [(0, K.A, 3), (1, K.A, 7), (2, K.A, 3), (3, K.B, 5), (4, K.B, 5), (5, K.B, 1), (6, K.C, 1), (7, K.C, 2)]
#guard (prog.tb.map Tab.toList).toOption == some [(0, K.A, 3), (1, K.A, 7)]
#guard (prog.sd.map Tab.toList).toOption == some [(0, K.C, 1), (1, K.C, 2), (2, K.B, 5), (3, K.B, 5), (4, K.B, 1), (5, K.A, 3), (6, K.A, 7), (7, K.A, 3)]
#guard (prog.tk.map Tab.toList).toOption == some [(0, K.A, 7), (1, K.B, 5), (2, K.B, 5)]
#guard (prog.lo.map Tab.toList).toOption == some [(0, 6), (1, 7), (2, 5)]
#guard (prog.fa.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.A, 3), (2, K.C, 1)]
#guard (prog.vc2.map Tab.toList).toOption == some [(0, (K.B, 5), 2), (1, (K.A, 3), 2), (2, (K.C, 1), 1), (3, (K.A, 7), 1), (4, (K.C, 2), 1), (5, (K.B, 1), 1)]
#guard (prog.ia2.map Tab.toList).toOption == some [(0, 6), (1, 3), (2, 5), (3, 1), (4, 7), (5, 0), (6, 2), (7, 4)]
#guard (prog.sd2.map Tab.toList).toOption == some [(0, K.A, 7), (1, K.B, 5), (2, K.B, 5), (3, K.A, 3), (4, K.A, 3), (5, K.C, 2), (6, K.C, 1), (7, K.B, 1)]
#guard (prog.co.map Tab.toList).toOption == some [(0, K.B, [5, 5, 1]), (1, K.A, [3, 7, 3]), (2, K.C, [1, 2])]
#guard (prog.cdk.map Tab.toList).toOption == some [((), 3)]
#guard (prog.cdv.map Tab.toList).toOption == some [((), 5)]
#guard (prog.fox.map Tab.toList).toOption == some [(0, 0), (1, 1), (2, 3), (3, 4), (4, 5), (5, 6)]
#guard (prog.mk.map Tab.toList).toOption == some [((), K.B)]
#guard (prog.mv.map Tab.toList).toOption == some [((), 5)]

end Rel.Lang.TestFrameGroup
