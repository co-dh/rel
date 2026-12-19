module   public import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameJoinCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The null rows of `Rel.Programs.FrameCalc`/`FrameJoinCalc` (plan M4) on the fixture `x` of `TestFrameCols` (keys
    `A B C` coded `0 1 2`), against rows worked by hand. A null is built with `tot` and read back through an impute
    (`d40`, `dB0`). Its own module, as `FrameJoinCalcTest`.
    Not ported: imputeWith the integer quotient `sum div length` of the values present (GEN-F2: `div` is no `Rel.Prog`
    word yet; `Row.div` runs, as `TestCmpMeet` shows): `nc [summarize(L(nc inr°) ⟨sum, length⟩div, nc inr°), 𝟙]` =
    {(0,5),(1,5),(2,5),(3,5),(4,7),(5,5),(6,5),(7,3)}, (5+5+7+3) div 4 = 5. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameGroupCalc Rel.Programs.FrameJoinCalc

namespace Rel.Lang.TestFrameNull

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev S : Obj := Obj.long
def S.U : S ⟶ S := range 0 1
abbrev S.a : S.El := 0
abbrev S.b : S.El := 1

def x : Obj.long ⟶ K × Obj.long :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
def d40 : Obj.one + Obj.long ⟶ Obj.long := [({((), 40)} : Obj.one ⟶ Obj.long), 𝟙]
def dB0 : Obj.one + (K × Obj.long) ⟶ K × Obj.long := [({((), (K.B, 0))} : Obj.one ⟶ K × Obj.long), 𝟙]

-- a nullable column beside `k`: a value at positions 0 2 4 7, null at 1 3 5 6
def nc : Obj.long ⟶ Obj.one + Obj.long := Row.dom x ≫ tot {(0, 5), (2, 5), (4, 7), (7, 3)}
def xn : Obj.long ⟶ K × (Obj.one + Obj.long) := pair (x ≫ π₁) nc
def fj1 : Obj.long ⟶ K × Obj.long := filterJust (𝟙 : Obj.long ⟶ Obj.long) π₂ xn ≫ pair π₁ (π₂ ≫ inr°)
def fn : Obj.long ⟶ K := filterNothing (𝟙 : Obj.long ⟶ Obj.long) π₂ xn ≫ π₁
-- `v = 5 3 5 1 7 2 1 3` moved down one and two rows, then up; the null reads as 40
def sh1 : Obj.long ⟶ Obj.long := shift {((), 1)} (x ≫ π₂) ≫ d40
def sh2 : Obj.long ⟶ Obj.long := shift {((), 2)} (x ≫ π₂) ≫ d40
def nx1 : Obj.long ⟶ Obj.long := next {((), 1)} (x ≫ π₂) ≫ d40
def nx2 : Obj.long ⟶ Obj.long := next {((), 2)} (x ≫ π₂) ≫ d40
-- a difference may be negative: 3−5, 5−3, 1−5, 7−1, 2−7, 1−2, 3−1
def v : Obj.long ⟶ Obj.long := {(0, 5), (1, 3), (2, 5), (3, 1), (4, 7), (5, 2), (6, 1), (7, 3)}
def df : Obj.long ⟶ Obj.long := diff {((), 1)} v ≫ d40
-- `y` has keys A C: x's A rows 1 4 7 meet (A,9), its C rows 3 5 meet (C,8), its B rows 0 2 6 the null, read as (B,0)
def y : Obj.long ⟶ K × Obj.long := {(0, (K.A, 9)), (1, (K.C, 8))}
def lj : Obj.long ⟶ (K × Obj.long) × (K × Obj.long) := leftJoin (𝟙 : Obj.long ⟶ Obj.long) π₁ π₁ x y ≫ pair π₁ (π₂ ≫ dB0)
def rj : Obj.long ⟶ (K × Obj.long) × (K × Obj.long) := rightJoin (𝟙 : Obj.long ⟶ Obj.long) π₁ π₁ y x ≫ pair (π₁ ≫ dB0) π₂
-- y's (A,9) meets x's 1 4 7, (C,8) meets 3 5; then x's B rows 0 2 6, null on the left
def fj : Obj.long ⟶ (K × Obj.long) × (K × Obj.long) :=
  fullOuterJoin (𝟙 : Obj.long ⟶ Obj.long) π₁ π₁ y x ≫ pair (π₁ ≫ dB0) (π₂ ≫ dB0)
-- toMaybe, fromJust, isJust, isNothing, whenPresent (succ, the null read as 40)
def v1 : Obj.long ⟶ Obj.long := x ≫ π₂
def v2 : Obj.long ⟶ Obj.long := x ≫ π₂ ≫ inr ≫ d40
def ncv : Obj.long ⟶ Obj.long := nc ≫ inr°
def ncj : Obj.long ⟶ Obj.long := Row.dom (nc ≫ inr°)
def ncn : Obj.long ⟶ Obj.long := Row.dom (nc ≫ inl°)
def ncs : Obj.long ⟶ Obj.long := nullLift (succ (𝟙 : Obj.long ⟶ Obj.long)) nc ≫ d40
def nu : Obj.one ⟶ Obj.long := nulls (𝟙 : Obj.long ⟶ Obj.long) π₂ xn
-- fills: 5 · 5 · 7 · · 3 → 5 5 5 5 7 7 7 3; a leading null stays: · · 4 · · 1 · · → · · 4 4 4 1 1 1
def fi : Obj.long ⟶ Obj.long := fills (𝟙 : Obj.long ⟶ Obj.long) nc ≫ d40
def n2 : Obj.long ⟶ Obj.one + Obj.long := Row.dom x ≫ tot {(2, 4), (5, 1)}
def fi2 : Obj.long ⟶ Obj.long := fills (𝟙 : Obj.long ⟶ Obj.long) n2 ≫ d40
-- relu of `v − 3` = 2 0 2 −2 4 −1 −2 0
def relu : Obj.long ⟶ Obj.long :=
  v ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 3)} : Obj.one ⟶ Obj.long)) ≫ minus ≫ pair 𝟙 ((⊤ : Obj.long ⟶ Obj.one) ≫ ({((), 0)} : Obj.one ⟶ Obj.long)) ≫ Row.max
-- aj: quotes A at 2 and 6, C at 1, B at 9; each x row takes its key's latest quote at or before its `v`
def q : Obj.long ⟶ K × Obj.long := {(0, (K.A, 2)), (1, (K.A, 6)), (2, (K.C, 1)), (3, (K.B, 9))}
def aq : Obj.long ⟶ (K × Obj.long) × (K × Obj.long) := aj (𝟙 : Obj.long ⟶ Obj.long) π₁ π₂ π₁ π₂ x q ≫ pair π₁ (π₂ ≫ dB0)
-- aj on tied times, as q: A quotes 0 and 2 both at time 2, C quotes 1 and 4 both at 1; the later position wins
-- (A at 3 → 12, C at 1 and 2 → 14, A at 7 → 13); B has no quote: the null, read as 0
def qt : Obj.long ⟶ K × (Obj.long × Obj.long) :=
  {(0, (K.A, (2, 10))), (1, (K.C, (1, 11))), (2, (K.A, (2, 12))), (3, (K.A, (6, 13))), (4, (K.C, (1, 14))),
    (5, (K.C, (3, 15)))}
def aqt : Obj.long ⟶ (K × Obj.long) × Obj.long :=
  aj (𝟙 : Obj.long ⟶ Obj.long) π₁ π₂ π₁ (π₂ ≫ π₁) x qt ≫ pair π₁ (π₂ ≫ [({((), 0)} : Obj.one ⟶ Obj.long), π₂ ≫ π₂])
-- times apart from the positions and values: A at 50 meets A's quote at 30, B at 20 the one at 20, A at 10 none (0),
-- A at 70 the two at 60, the later (4) winning
def x2 : Obj.long ⟶ K × Obj.long := {(0, (K.A, 50)), (1, (K.B, 20)), (2, (K.A, 10)), (3, (K.A, 70))}
def q2 : Obj.long ⟶ K × (Obj.long × Obj.long) :=
  {(0, (K.A, (30, 1))), (1, (K.A, (60, 2))), (2, (K.B, (20, 3))), (3, (K.A, (60, 4)))}
def aq2 : Obj.long ⟶ (K × Obj.long) × Obj.long :=
  aj (𝟙 : Obj.long ⟶ Obj.long) π₁ π₂ π₁ (π₂ ≫ π₁) x2 q2 ≫ pair π₁ (π₂ ≫ [({((), 0)} : Obj.one ⟶ Obj.long), π₂ ≫ π₂])
-- pivot wide of (k, q, v): (A,a) 1+4, (B,a) 2, (A,b) 3, (C,b) 5; keys in first-occurrence order A B C, null as 0
def t3 : Obj.long ⟶ K × (S × Obj.long) :=
  {(0, (K.A, (S.a, 1))), (1, (K.B, (S.a, 2))), (2, (K.A, (S.b, 3))), (3, (K.A, (S.a, 4))), (4, (K.C, (S.b, 5)))}
def sa : Obj.one ⟶ S := {((), S.a)}
def sb : Obj.one ⟶ S := {((), S.b)}
def pw : Obj.long ⟶ K × (Obj.long × Obj.long) :=
  pivotWide (𝟙 : Obj.long ⟶ Obj.long) π₁ (π₂ ≫ π₁) sa sb (L (t3 ≫ π₂ ≫ π₂) ≫ sum) t3 ≫
    pair π₁ (pair (π₂ ≫ π₁ ≫ [({((), 0)} : Obj.one ⟶ Obj.long), 𝟙]) (π₂ ≫ π₂ ≫ [({((), 0)} : Obj.one ⟶ Obj.long), 𝟙]))

#rel_compile prog

#guard (prog.fj1.map Tab.toList).toOption == some [(0, K.B, 5), (1, K.B, 5), (2, K.A, 7), (3, K.A, 3)]
#guard (prog.fn.map Tab.toList).toOption == some [(0, K.A), (1, K.C), (2, K.C), (3, K.B)]
#guard (prog.sh1.map Tab.toList).toOption == some [(0, 40), (1, 5), (2, 3), (3, 5), (4, 1), (5, 7), (6, 2), (7, 1)]
#guard (prog.sh2.map Tab.toList).toOption == some [(0, 40), (1, 40), (2, 5), (3, 3), (4, 5), (5, 1), (6, 7), (7, 2)]
#guard (prog.nx1.map Tab.toList).toOption == some [(0, 3), (1, 5), (2, 1), (3, 7), (4, 2), (5, 1), (6, 3), (7, 40)]
#guard (prog.nx2.map Tab.toList).toOption == some [(0, 5), (1, 1), (2, 7), (3, 2), (4, 1), (5, 3), (6, 40), (7, 40)]
#guard (prog.df.map Tab.toList).toOption == some [(0, 40), (1, -2), (2, 2), (3, -4), (4, 6), (5, -5), (6, -1), (7, 2)]
#guard (prog.lj.map Tab.toList).toOption == some [(0, (K.B, 5), (K.B, 0)), (1, (K.A, 3), (K.A, 9)),
  (2, (K.B, 5), (K.B, 0)), (3, (K.C, 1), (K.C, 8)), (4, (K.A, 7), (K.A, 9)), (5, (K.C, 2), (K.C, 8)),
  (6, (K.B, 1), (K.B, 0)), (7, (K.A, 3), (K.A, 9))]
#guard (prog.rj.map Tab.toList).toOption == some [(0, (K.B, 0), (K.B, 5)), (1, (K.A, 9), (K.A, 3)),
  (2, (K.B, 0), (K.B, 5)), (3, (K.C, 8), (K.C, 1)), (4, (K.A, 9), (K.A, 7)), (5, (K.C, 8), (K.C, 2)),
  (6, (K.B, 0), (K.B, 1)), (7, (K.A, 9), (K.A, 3))]
#guard (prog.fj.map Tab.toList).toOption == some [(0, (K.A, 9), (K.A, 3)), (1, (K.A, 9), (K.A, 7)),
  (2, (K.A, 9), (K.A, 3)), (3, (K.C, 8), (K.C, 1)), (4, (K.C, 8), (K.C, 2)), (5, (K.B, 0), (K.B, 5)),
  (6, (K.B, 0), (K.B, 5)), (7, (K.B, 0), (K.B, 1))]
-- `x π₂ inr [{(∗,40)}, 𝟙] = x π₂`: the two runs agree
#guard (do pure ((← prog.v1.map Tab.toList) == (← prog.v2.map Tab.toList))).toOption == some true
#guard (prog.ncv.map Tab.toList).toOption == some [(0, 5), (2, 5), (4, 7), (7, 3)]
#guard (prog.ncj.map Tab.toList).toOption == some [(0, 0), (2, 2), (4, 4), (7, 7)]
#guard (prog.ncn.map Tab.toList).toOption == some [(1, 1), (3, 3), (5, 5), (6, 6)]
#guard (prog.ncs.map Tab.toList).toOption == some [(0, 6), (1, 40), (2, 6), (3, 40), (4, 8), (5, 40), (6, 40), (7, 4)]
#guard (prog.nu.map Tab.toList).toOption == some [((), 4)]
#guard (prog.fi.map Tab.toList).toOption == some [(0, 5), (1, 5), (2, 5), (3, 5), (4, 7), (5, 7), (6, 7), (7, 3)]
#guard (prog.fi2.map Tab.toList).toOption == some [(0, 40), (1, 40), (2, 4), (3, 4), (4, 4), (5, 1), (6, 1), (7, 1)]
#guard (prog.relu.map Tab.toList).toOption == some [(0, 2), (1, 0), (2, 2), (3, 0), (4, 4), (5, 0), (6, 0), (7, 0)]
#guard (prog.aq.map Tab.toList).toOption == some [(0, (K.B, 5), (K.B, 0)), (1, (K.A, 3), (K.A, 2)),
  (2, (K.B, 5), (K.B, 0)), (3, (K.C, 1), (K.C, 1)), (4, (K.A, 7), (K.A, 6)), (5, (K.C, 2), (K.C, 1)),
  (6, (K.B, 1), (K.B, 0)), (7, (K.A, 3), (K.A, 2))]
#guard (prog.aqt.map Tab.toList).toOption == some [(0, (K.B, 5), 0), (1, (K.A, 3), 12), (2, (K.B, 5), 0),
  (3, (K.C, 1), 14), (4, (K.A, 7), 13), (5, (K.C, 2), 14), (6, (K.B, 1), 0), (7, (K.A, 3), 12)]
#guard (prog.aq2.map Tab.toList).toOption == some [(0, (K.A, 50), 1), (1, (K.B, 20), 3), (2, (K.A, 10), 0),
  (3, (K.A, 70), 4)]
#guard (prog.pw.map Tab.toList).toOption == some [(0, K.A, 5, 3), (1, K.B, 2, 0), (2, K.C, 0, 5)]

end Rel.Lang.TestFrameNull
