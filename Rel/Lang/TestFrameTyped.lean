module 
   public import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameJoinCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Programs.FrameStatCalc public meta import Rel.Programs.FrameStatCalc @[expose] public section

rel_module

/-! The dataframe library on columns at typed objects (`D` a `date`, `F` an `f64`): the verbs that only compare, order
    and match values run unchanged, as do `sums` at `f64` values and `aj` along a date; `daysBetween` reads dates as
    day counts. A date is written as its day count since 1970.01.01 (2022.01.08 is 19000): `rel_module` has no date
    literal. Expected rows worked by hand. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc
  Rel.Programs.FrameStatCalc

namespace Rel.Lang.TestFrameTyped

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev D : Obj := .atom .date
abbrev T : Obj := .atom .datetime
abbrev H : Obj := .atom .f32

-- the days: 2021.12.29 18990, 2022.01.03 18995, 2022.01.08 19000, 2022.01.09 19001, 2022.01.13 19005,
-- 2022.01.18 19010, 2016.07.18 17000, 2019.04.14 18000
def x : Obj.long ⟶ D × F := {(0, (19000, 2.5)), (1, (18990, -1.5)), (2, (19000, -0.5)), (3, (19005, 10))}
-- by `f`: -1.5 at 1, -0.5 at 2, 2.5 at 0, 10 at 3 (the order is the number's)
def sf : Obj.long ⟶ D × F := sortBy (𝟙 : Obj.long ⟶ Obj.long) π₂ x
def sfd : Obj.long ⟶ D × F := sortByDesc (𝟙 : Obj.long ⟶ Obj.long) π₂ x
-- by date, ties (19000 at 0 and 2) in position order
def sd : Obj.long ⟶ D × F := sortBy (𝟙 : Obj.long ⟶ Obj.long) π₁ x
def tk : Obj.long ⟶ D × F := topK (𝟙 : Obj.long ⟶ Obj.long) {((), 2)} π₂ x
-- dates by first occurrence
def ds : Obj.long ⟶ D := distinct (𝟙 : Obj.long ⟶ Obj.long) (x ≫ π₁)
def vd : Obj.long ⟶ D × Obj.long := valueCounts (𝟙 : Obj.long ⟶ Obj.long) π₁ x
def lastBy : Obj.long ⟶ D × F := aggregate (𝟙 : Obj.long ⟶ Obj.long) π₁ (L (x ≫ π₂) ≫ Λ «∋» ≫ elems ≫ last) x
def mn : Obj.one ⟶ F := summarize (L (x ≫ π₂) ≫ Λ «∋» ≫ elems ≫ «at» 0) x
def mx : Obj.one ⟶ F := summarize (L (x ≫ π₂) ≫ Λ «∋» ≫ elems ≫ last) x
def mxd : Obj.one ⟶ D := summarize (L (x ≫ π₁) ≫ Λ «∋» ≫ elems ≫ last) x
-- join on a date (x's 0 2 meet y's 0, x's 3 meets y's 1) and on a float (x's 2 meets yf's 0, x's 3 yf's 1)
def y : Obj.long ⟶ D × K := {(0, (19000, K.A)), (1, (19005, K.B))}
def ij : Obj.long ⟶ (D × F) × (D × K) := innerJoin (𝟙 : Obj.long ⟶ Obj.long) π₁ π₁ x y
def yf : Obj.long ⟶ F × K := {(0, (-0.5, K.A)), (1, (10, K.B))}
def ijf : Obj.long ⟶ (D × F) × (F × K) := innerJoin (𝟙 : Obj.long ⟶ Obj.long) π₂ π₁ x yf
-- an integer column cast to `f64`, then sorted: 5 3 7 → 3 5 7
def v : Obj.long ⟶ Obj.long := {(0, 5), (1, 3), (2, 7)}
def sv : Obj.long ⟶ F := sortBy (𝟙 : Obj.long ⟶ Obj.long) 𝟙 (v ≫ Row.«$»)

-- `aj` with a date time column: per `xa` row the last `q` row of its key at a day ≤ its own: 0 (A,2022.01.08) meets
-- 2021.12.29 (2022.01.09 is later); 1 (A,2022.01.18) meets 2022.01.09; 2 (B,2016.07.18) none (B's 2019.04.14 is
-- later); 3 (A,2019.04.14) none; none reads (C,(0,0))
def q : Obj.long ⟶ K × (D × Obj.long) := {(0, (K.A, (18990, 1))), (1, (K.A, (19001, 2))), (2, (K.B, (18000, 3)))}
def xa : Obj.long ⟶ K × D := {(0, (K.A, 19000)), (1, (K.A, 19010)), (2, (K.B, 17000)), (3, (K.A, 18000))}
def a : Obj.long ⟶ (K × D) × (K × (D × Obj.long)) :=
  aj (𝟙 : Obj.long ⟶ Obj.long) π₁ π₂ π₁ (π₂ ≫ π₁) xa q ≫ ⟨π₁, π₂ ≫ [{((), (K.C, (0, 0)))}, 𝟙]⟩

-- `daysBetween(a, b)`, generic in the date object: by hand 8 − 3 = 5, 29 Dec to 8 Jan −10, 31 days + leap Feb's
-- 29 = 60 (2024.03.01 is 19783, 2024.01.01 19723)
def d : Obj.long ⟶ D := {(0, 19000), (1, 18990), (2, 19783)}
def e : Obj.long ⟶ D := {(0, 18995), (1, 19000), (2, 19723)}
def dz : Obj.long ⟶ Obj.long := d ≫ Row.«$»
def db : Obj.long ⟶ Obj.long := daysBetween d e

-- `max`/`min` at a `date` and an `f64` column: the integer order of the days, IEEE's order
def ox : Obj.long ⟶ D × F := {(0, (19000, 2.5)), (1, (18990, -1.5)), (2, (19000, -0.5)), (3, (19005, 10))}
def oc : D ⟶ D := {(18990, 18995), (19000, 18995), (19005, 18995)}
def mf : Obj.long ⟶ F := ox ≫ π₂ ≫ ⟨𝟙, 𝟙⟩ ≫ Row.max
def md : Obj.long ⟶ D := ox ≫ π₁ ≫ ⟨𝟙, 𝟙⟩ ≫ Row.max
def mnc : Obj.long ⟶ D := ox ≫ π₁ ≫ ⟨𝟙, oc⟩ ≫ Row.min
def mxc : Obj.long ⟶ D := ox ≫ π₁ ≫ ⟨𝟙, oc⟩ ≫ Row.max

-- `sums` with its positions at a `date` and at a `datetime`: A in day order 18990 → 4, 19000 → 4+3 = 7,
-- 19005 → 7−2 = 5; B: 19000 → 5; a negative datetime first: −5 → 2, 10^9 → 2+1 = 3; B: 10
def tx : K × D ⟶ Obj.long := {((K.A, 19000), 3), ((K.A, 18990), 4), ((K.B, 19000), 5), ((K.A, 19005), -2)}
def tsx : K × D ⟶ Obj.long := Row.sums tx
def ty : K × T ⟶ Obj.long := {((K.A, 1000000000), 1), ((K.A, -5), 2), ((K.B, 7), 10)}
def tsy : K × T ⟶ Obj.long := Row.sums ty

-- `sum` at an `f64` column: the left fold of the IEEE sums from the first element (q's order): 0 + 2.5 − 1.5 = 1;
-- 0 + 1 = 1, 1 + 1e16 = 1e16 (the spacing there is 2, the tie rounds to the even 1e16), 1e16 − 1e16 = 0
def ff : Obj.long ⟶ F := {(0, 2.5), (1, -1.5)}
def fsf : Obj.one ⟶ F := summarize (L ff ≫ ⦇{((), 0)}, plus⦈) ff
def fg : Obj.long ⟶ F := {(0, 1.0), (1, 1e16), (2, -1e16)}
def fsg : Obj.one ⟶ F := summarize (L fg ≫ ⦇{((), 0)}, plus⦈) fg

-- `sums` at `f64` values, left to right along the positions: A 1, 1e16, 0 (the exact sum is 1); B −1.5, +0;
-- `0 % 0` (NaN) is no row, so position 1 has no value: 1, then 1 + 3 = 4; +0 + −0 = +0
def fx : K × Obj.long ⟶ F := {((K.A, 0), 1.0), ((K.A, 1), 1e16), ((K.A, 2), -1e16), ((K.B, 0), -1.5), ((K.B, 1), 1.5)}
def fsx : K × Obj.long ⟶ F := Row.sums fx
def fz : Obj.long ⟶ F := {(0, 0.0)}
def fp : K × Obj.long ⟶ Obj.long := {((K.A, 1), 0)}
def fy : K × Obj.long ⟶ F := {((K.A, 0), 1.0), ((K.A, 2), 3.0)} ⊔ fp ≫ ⟨fz, fz⟩ ≫ Row.divide
def fsy : K × Obj.long ⟶ F := Row.sums fy
def fm : K × Obj.long ⟶ F := {((K.A, 0), -0.0)}
def fsm : K × Obj.long ⟶ F := Row.sums fm

-- `sums` and `sum` at `f32` values: the `f64` sum rounded once to `f32`; `2^24 + 1` is a tie and rounds to the
-- even `2^24`, `2^24 + 2` is exact; `0.1 + 0.2` is the `f32` nearest `0.3`. The column `sum` at `f32` (`f64` sum
-- rounded once) stays out: `#rel_compile` refuses the rounding cast `$` from `f64` to `f32`
def hx : K × Obj.long ⟶ H := {((K.A, 0), 16777216.0), ((K.A, 1), 1.0), ((K.A, 2), 1.0)}
def hsx : K × Obj.long ⟶ H := Row.sums hx
def hg : Obj.long ⟶ H := {(0, 0.1), (1, 0.2)}
def hsg : Obj.one ⟶ H := summarize (L hg ≫ ⦇{((), 0)}, plus⦈) hg

#rel_compile prog

#guard (prog.sf.map Tab.toList).toOption == some [(0, (18990, -1.5)), (1, (19000, -0.5)), (2, (19000, 2.5)), (3, (19005, 10))]
#guard (prog.sfd.map Tab.toList).toOption == some [(0, (19005, 10)), (1, (19000, 2.5)), (2, (19000, -0.5)), (3, (18990, -1.5))]
#guard (prog.sd.map Tab.toList).toOption == some [(0, (18990, -1.5)), (1, (19000, 2.5)), (2, (19000, -0.5)), (3, (19005, 10))]
#guard (prog.tk.map Tab.toList).toOption == some [(0, (19005, 10)), (1, (19000, 2.5))]
#guard (prog.ds.map Tab.toList).toOption == some [(0, 19000), (1, 18990), (2, 19005)]
#guard (prog.vd.map Tab.toList).toOption == some [(0, (19000, 2)), (1, (18990, 1)), (2, (19005, 1))]
#guard (prog.lastBy.map Tab.toList).toOption == some [(0, (19000, 2.5)), (1, (18990, -1.5)), (2, (19005, 10))]
#guard (prog.mn.map Tab.toList).toOption == some [((), -1.5)]
#guard (prog.mx.map Tab.toList).toOption == some [((), 10)]
#guard (prog.mxd.map Tab.toList).toOption == some [((), 19005)]
#guard (prog.ij.map Tab.toList).toOption ==
  some [(0, ((19000, 2.5), (19000, K.A))), (1, ((19000, -0.5), (19000, K.A))), (2, ((19005, 10), (19005, K.B)))]
#guard (prog.ijf.map Tab.toList).toOption == some [(0, ((19000, -0.5), (-0.5, K.A))), (1, ((19005, 10), (10, K.B)))]
#guard (prog.sv.map Tab.toList).toOption == some [(0, 3), (1, 5), (2, 7)]
#guard (prog.a.map Tab.toList).toOption == some [(0, ((K.A, 19000), (K.A, (18990, 1)))),
  (1, ((K.A, 19010), (K.A, (19001, 2)))), (2, ((K.B, 17000), (K.C, (0, 0)))), (3, ((K.A, 18000), (K.C, (0, 0))))]
#guard (prog.dz.map Tab.toList).toOption == some [(0, 19000), (1, 18990), (2, 19783)]
#guard (prog.db.map Tab.toList).toOption == some [(0, 5), (1, -10), (2, 60)]
#guard (prog.mf.map Tab.toList).toOption == some [(0, 2.5), (1, -1.5), (2, -0.5), (3, 10)]
#guard (prog.md.map Tab.toList).toOption == some [(0, 19000), (1, 18990), (2, 19000), (3, 19005)]
#guard (prog.mnc.map Tab.toList).toOption == some [(0, 18995), (1, 18990), (2, 18995), (3, 18995)]
#guard (prog.mxc.map Tab.toList).toOption == some [(0, 19000), (1, 18995), (2, 19000), (3, 19005)]
#guard (prog.tsx.map Tab.toList).toOption ==
  some [((K.A, 18990), 4), ((K.A, 19000), 7), ((K.A, 19005), 5), ((K.B, 19000), 5)]
#guard (prog.tsy.map Tab.toList).toOption == some [((K.A, -5), 2), ((K.A, 1000000000), 3), ((K.B, 7), 10)]
#guard (prog.fsf.map Tab.toList).toOption == some [((), 1.0)]
#guard (prog.fsg.map Tab.toList).toOption == some [((), 0.0)]
#guard (prog.fsx.map Tab.toList).toOption ==
  some [((K.A, 0), 1.0), ((K.A, 1), 1e16), ((K.A, 2), 0.0), ((K.B, 0), -1.5), ((K.B, 1), 0.0)]
#guard (prog.fsy.map Tab.toList).toOption == some [((K.A, 0), 1.0), ((K.A, 2), 4.0)]
#guard (prog.fsm.map Tab.toList).toOption == some [((K.A, 0), 0.0)]
#guard (prog.hsx.map Tab.toList).toOption == some [((K.A, 0), 16777216.0), ((K.A, 1), 16777216.0), ((K.A, 2), 16777218.0)]
#guard (prog.hsg.map Tab.toList).toOption == some [((), 0.3)]


-- the word itself: `0.1f`, `0.2f` widened, added in `f64`, rounded once
#guard (Rel.Kernel.Op.eval .fadd (Rel.Kernel.Op.widen32 0x3dcccccd) (Rel.Kernel.Op.widen32 0x3e4ccccd)).toOption.map
  (Rel.Kernel.Op.ftoWord .f32) == some 0x3e99999a

end Rel.Lang.TestFrameTyped
