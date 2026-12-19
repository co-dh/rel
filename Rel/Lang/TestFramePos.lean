module   public import Rel.Programs.FrameCalc public meta import Rel.Programs.FrameCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The position rows of `Rel.Programs.FrameCalc` on the fixture of `TestFrameCols`, against rows worked by hand:
    `v > 2` holds at 0 1 2 4 7; the last 3 rows are 5 6 7; a running sum of `v` per key B 5 10 11, A 3 10 13, C 1 3; an
    empty frame's first value is the null, read as 40. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Lang.TestFramePos

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2

/-- `k = B A B C A C B A`, `v = 5 3 5 1 7 2 1 3`. -/
def x : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
/-- `v > 2`: `max(v, 3) = v` -/
def big : Obj.long ⟶ Obj.long := Row.dom (pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 3)} : Obj.one ⟶ Obj.long)) ≫ Row.max ⊓ 𝟙)
def t3 : Obj.long ⟶ K × Obj.long := Take (𝟙 : Obj.long ⟶ Obj.long) ({((), 3)} : Obj.one ⟶ Obj.long) x
def d3 : Obj.long ⟶ K × Obj.long := Drop (𝟙 : Obj.long ⟶ Obj.long) ({((), 3)} : Obj.one ⟶ Obj.long) x
def rg : Obj.long ⟶ K × Obj.long := range (𝟙 : Obj.long ⟶ Obj.long) ({((), 2)} : Obj.one ⟶ Obj.long) ({((), 5)} : Obj.one ⟶ Obj.long) x
def pz : Obj.long ⟶ Obj.long := asc (𝟙 : Obj.long ⟶ Obj.long) (Row.dom (x ≫ π₂ ≫ big))
def fb : Obj.long ⟶ K × Obj.long := filterBy (𝟙 : Obj.long ⟶ Obj.long) (Row.dom (π₂ ≫ big)) x
def tm3 : Obj.long ⟶ K × Obj.long := RTake (𝟙 : Obj.long ⟶ Obj.long) ({((), 3)} : Obj.one ⟶ Obj.long) x
def tm10 : Obj.long ⟶ K × Obj.long := RTake (𝟙 : Obj.long ⟶ Obj.long) ({((), 10)} : Obj.one ⟶ Obj.long) x
def dm3 : Obj.long ⟶ K × Obj.long := RDrop (𝟙 : Obj.long ⟶ Obj.long) ({((), 3)} : Obj.one ⟶ Obj.long) x
def dm10 : Obj.long ⟶ K × Obj.long := RDrop (𝟙 : Obj.long ⟶ Obj.long) ({((), 10)} : Obj.one ⟶ Obj.long) x
def ro : Obj.long ⟶ Obj.long := rolling (𝟙 : Obj.long ⟶ Obj.long) ({((), 3)} : Obj.one ⟶ Obj.long) (L (x ≫ π₂) ≫ sum) x
def ca : Obj.long ⟶ Obj.long := cumAgg (𝟙 : Obj.long ⟶ Obj.long) (L (x ≫ π₂) ≫ sum) x
def cs : Obj.long ⟶ Obj.long := cumSum (x ≫ π₂)
def sbk : Obj.long ⟶ Obj.long := sumsBy (x ≫ π₁) (x ≫ π₂)
def fn : Obj.one ⟶ Obj.long := firstOrNothing (x ≫ π₂) ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def ln : Obj.one ⟶ Obj.long := lastOrNothing (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₂) ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def fe : Obj.one ⟶ Obj.long := firstOrNothing (Take (𝟙 : Obj.long ⟶ Obj.long) ({((), 0)} : Obj.one ⟶ Obj.long) (x ≫ π₂)) ≫ [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]

#rel_compile prog

#guard (prog.t3.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.A, 3), (2, K.B, 5)]
#guard (prog.d3.map Tab.toList).toOption == some [(0, K.C, 1), (1, K.A, 7), (2, K.C, 2), (3, K.B, 1), (4, K.A, 3)]
#guard (prog.rg.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.C, 1), (2, K.A, 7)]
#guard (prog.pz.map Tab.toList).toOption == some [(0, 0), (1, 1), (2, 2), (3, 4), (4, 7)]
#guard (prog.fb.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.A, 3), (2, K.B, 5), (3, K.A, 7), (4, K.A, 3)]
#guard (prog.tm3.map Tab.toList).toOption == some [(0, K.C, 2), (1, K.B, 1), (2, K.A, 3)]
-- 10 rows past the 8: no frame (owner M), as `dm10`
#guard (prog.tm10.map Tab.toList).toOption == some []
#guard (prog.dm3.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.A, 3), (2, K.B, 5), (3, K.C, 1), (4, K.A, 7)]
#guard (prog.dm10.map Tab.toList).toOption == some []
#guard (prog.ro.map Tab.toList).toOption == some [(0, 5), (1, 8), (2, 13), (3, 9), (4, 13), (5, 10), (6, 10), (7, 6)]
#guard (prog.ca.map Tab.toList).toOption == some [(0, 5), (1, 8), (2, 13), (3, 14), (4, 21), (5, 23), (6, 24), (7, 27)]
#guard (prog.cs.map Tab.toList).toOption == some [(0, 5), (1, 8), (2, 13), (3, 14), (4, 21), (5, 23), (6, 24), (7, 27)]
#guard (prog.sbk.map Tab.toList).toOption == some [(0, 5), (1, 3), (2, 10), (3, 1), (4, 10), (5, 3), (6, 11), (7, 13)]
#guard (prog.fn.map Tab.toList).toOption == some [((), 5)]
#guard (prog.ln.map Tab.toList).toOption == some [((), 3)]
#guard (prog.fe.map Tab.toList).toOption == some [((), 40)]

end Rel.Lang.TestFramePos
