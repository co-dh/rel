module   public import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameJoinCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! One `#guard` per row of `Rel.Programs.FrameJoinCalc` that no theorem describes (`doc/rel-lean-subset.zh.typ` E4):
    the fixture `x` of `TestFrameCols` (keys `A B C` coded `0 1 2`) against `y` (keys A C A) and `y2` sharing rows
    with `x`, against rows worked by hand (`TestFrameJoin`'s). Its own module, because one `#rel_compile` of the
    library and its fixtures runs past a declaration's heartbeats. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Rel.Programs.FrameJoinCalcTest

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
/-- The column names `a`, `b`. -/
abbrev S : Obj := Obj.long
def S.U : S ⟶ S := range 0 1
abbrev S.a : S.El := 0
abbrev S.b : S.El := 1

def x : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
def y : Obj.long ⟶ K × Obj.long := {(0, (K.A, 9)), (1, (K.C, 8)), (2, (K.A, 6))}
def y2 : Obj.long ⟶ K × Obj.long := {(0, (K.A, 3)), (1, (K.C, 2)), (2, (K.B, 4))}
def w : Obj.long ⟶ Obj.long × Obj.long := {(0, (1, 2)), (1, (3, 4)), (2, (5, 6))}
def t : Obj.long ⟶ K × (Obj.long × Obj.long) := {(0, (K.A, (1, 2))), (1, (K.B, (3, 4))), (2, (K.C, (5, 6)))}
def sa : Obj.one ⟶ S := {((), S.a)}
def sb : Obj.one ⟶ S := {((), S.b)}

def j : Obj.long ⟶ Obj.long := J π₁ π₁ x y
def sj : Obj.long ⟶ K × Obj.long := semiJoin (𝟙 : Obj.long ⟶ Obj.long) π₁ π₁ x y
def anj : Obj.long ⟶ K × Obj.long := antiJoin (𝟙 : Obj.long ⟶ Obj.long) π₁ π₁ x y
def ap : Obj.long ⟶ K × Obj.long := append (𝟙 : Obj.long ⟶ Obj.long) x y
def ur : Obj.long ⟶ K × Obj.long := unionRows (𝟙 : Obj.long ⟶ Obj.long) x y
def ix : Obj.long ⟶ K × Obj.long := intersect (𝟙 : Obj.long ⟶ Obj.long) x y2
def df : Obj.long ⟶ K × Obj.long := difference (𝟙 : Obj.long ⟶ Obj.long) x y2
def sd : Obj.long ⟶ K × Obj.long := symmetricDifference (𝟙 : Obj.long ⟶ Obj.long) x y2
def me : Obj.long ⟶ S × Obj.long := melt (𝟙 : Obj.long ⟶ Obj.long) sa π₁ sb π₂ w
def pl : Obj.long ⟶ K × (S × Obj.long) := pivotLong (𝟙 : Obj.long ⟶ Obj.long) π₁ sa (π₂ ≫ π₁) sb (π₂ ≫ π₂) t
def ij : Obj.long ⟶ (K × Obj.long) × (K × Obj.long) := innerJoin (𝟙 : Obj.long ⟶ Obj.long) π₁ π₁ x y
-- `R × S` is `⟨π₁ ≫ R, π₂ ≫ S⟩`: the product spelling of the join gives `ij`'s rows
def ijProd : Obj.long ⟶ (K × Obj.long) × (K × Obj.long) := asc (𝟙 : Obj.long ⟶ Obj.long) (ran ⟨𝟙, j⟩) ≫ (x × y)
-- a pair of columns as the key: x's (k, v) against y3's (k, first value); x's rows 3 and 5 have no match
def y3 : Obj.long ⟶ K × (Obj.long × Obj.long) := {(0, (K.A, (3, 11))), (1, (K.B, (5, 12))), (2, (K.A, (7, 13))), (3, (K.B, (1, 14)))}
def ij2 : Obj.long ⟶ (K × Obj.long) × (K × (Obj.long × Obj.long)) :=
  innerJoin (𝟙 : Obj.long ⟶ Obj.long) ⟨π₁, π₂⟩ ⟨π₁, π₂ ≫ π₁⟩ x y3
def cj : Obj.long ⟶ Obj.long × Obj.long := crossJoin (𝟙 : Obj.long ⟶ Obj.long) (Row.dom x) (Row.dom y)

#rel_compile prog

-- x's A rows 1 4 7 meet y's 0 2, its C rows 3 5 meet y's 1
#guard (prog.j.map Tab.toList).toOption == some [(1, 0), (1, 2), (3, 1), (4, 0), (4, 2), (5, 1), (7, 0), (7, 2)]
#guard (prog.sj.map Tab.toList).toOption == some [(0, K.A, 3), (1, K.C, 1), (2, K.A, 7), (3, K.C, 2), (4, K.A, 3)]
#guard (prog.anj.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.B, 5), (2, K.B, 1)]
-- `<>`, then union drops rows 2 and 7 (repeats of 0 and 1)
#guard (prog.ap.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.A, 3), (2, K.B, 5), (3, K.C, 1), (4, K.A, 7),
  (5, K.C, 2), (6, K.B, 1), (7, K.A, 3), (8, K.A, 9), (9, K.C, 8), (10, K.A, 6)]
#guard (prog.ur.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.A, 3), (2, K.C, 1), (3, K.A, 7), (4, K.C, 2),
  (5, K.B, 1), (6, K.A, 9), (7, K.C, 8), (8, K.A, 6)]
-- x's rows in y2: (A,3) at 1 7, (C,2) at 5
#guard (prog.ix.map Tab.toList).toOption == some [(0, K.A, 3), (1, K.C, 2)]
#guard (prog.df.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.C, 1), (2, K.A, 7), (3, K.B, 1)]
-- then y2's rows not in x: (B,4)
#guard (prog.sd.map Tab.toList).toOption ==
  some [(0, K.B, 5), (1, K.C, 1), (2, K.A, 7), (3, K.B, 1), (4, K.B, 4)]
#guard (prog.me.map Tab.toList).toOption ==
  some [(0, S.a, 1), (1, S.a, 3), (2, S.a, 5), (3, S.b, 2), (4, S.b, 4), (5, S.b, 6)]
#guard (prog.pl.map Tab.toList).toOption == some [(0, K.A, S.a, 1), (1, K.B, S.a, 3), (2, K.C, S.a, 5), (3, K.A, S.b, 2),
  (4, K.B, S.b, 4), (5, K.C, S.b, 6)]
-- numbered in (i, j) order
#guard (prog.ij.map Tab.toList).toOption == some [(0, (K.A, 3), (K.A, 9)), (1, (K.A, 3), (K.A, 6)), (2, (K.C, 1), (K.C, 8)),
  (3, (K.A, 7), (K.A, 9)), (4, (K.A, 7), (K.A, 6)), (5, (K.C, 2), (K.C, 8)), (6, (K.A, 3), (K.A, 9)), (7, (K.A, 3), (K.A, 6))]
#guard (do pure ((← prog.ij.map Tab.toList).isPerm (← prog.ijProd.map Tab.toList))).toOption == some true
#guard (prog.ij2.map Tab.toList).toOption == some [(0, (K.B, 5), (K.B, 5, 12)), (1, (K.A, 3), (K.A, 3, 11)),
  (2, (K.B, 5), (K.B, 5, 12)), (3, (K.A, 7), (K.A, 7, 13)), (4, (K.B, 1), (K.B, 1, 14)), (5, (K.A, 3), (K.A, 3, 11))]
-- `TestFrameJoin`'s `crossJoin(dom(x), dom(y))`: 8 × 3 rows, row `3i + j` pairing x's row `i` with y's row `j`
#guard (prog.cj.map Tab.toList).toOption == some [(0, 0, 0), (1, 0, 1), (2, 0, 2), (3, 1, 0), (4, 1, 1), (5, 1, 2), (6, 2, 0), (7, 2, 1),
  (8, 2, 2), (9, 3, 0), (10, 3, 1), (11, 3, 2), (12, 4, 0), (13, 4, 1), (14, 4, 2), (15, 5, 0),
  (16, 5, 1), (17, 5, 2), (18, 6, 0), (19, 6, 1), (20, 6, 2), (21, 7, 0), (22, 7, 1), (23, 7, 2)]

end Rel.Programs.FrameJoinCalcTest
