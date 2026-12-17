import Rel.Programs.FrameCalc

rel_module

/-! The column rows of the frame library (plan M0), each API row once on the eight-row fixture `x` (`k = B A B C A C B A`,
    `v = 5 3 5 1 7 2 1 3`), against rows worked by hand: sum 27, quotient 27 div 8 = 3. The frame is `I ⟶ K × N`,
    positions `I` the unbounded `Obj.long` (`FrameCalc`'s position object; the old `I = 0…15` only bounded it).
    `describe` runs in `TestFrameStat`; `framePow`/`frameRound` are the namespace `Num` below. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc

namespace Rel.Lang.TestFrameCols

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
abbrev K.C : K.El := 2
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 40
abbrev I : Obj := Obj.long

def x : I ⟶ K × N :=
  {(0, (K.B, 5)), (1, (K.A, 3)), (2, (K.B, 5)), (3, (K.C, 1)), (4, (K.A, 7)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 3))}
def big : N ⟶ N := Row.dom ((«<» N.U)° ≫ ({(2, ())} : N ⟶ Obj.one))
def z : I ⟶ N := {(0, 1), (1, 2), (2, 3)}
-- the null column built with `tot`: null at position 1
def w : I ⟶ Obj.one + N := Row.dom z ≫ tot {(0, 5), (2, 3)}
def c : I ⟶ K.L := {(0, [K.A, K.B, K.C]), (1, [K.B, K.A]), (2, [K.C, K.A, K.B])}
def code : K ⟶ N := {(K.A, 1), (K.B, 2)}
def ix : I ⟶ I := {(0, 3), (1, 0), (2, 3)}
def seven : N ⟶ N := {(7, 7)}

-- select, apply (double `v`), derive (append `v+v`)
def sel : I ⟶ K := x ≫ π₁
def app : I ⟶ K × N := x ≫ ⟨π₁, π₂ ≫ ⟨𝟙, 𝟙⟩ ≫ plus⟩
def der : I ⟶ (K × N) × N := x ≫ ⟨𝟙, π₂ ≫ ⟨𝟙, 𝟙⟩ ≫ plus⟩
-- applyWhere: `succ` on `v` of the rows keyed A (positions 1 4 7)
def aw : I ⟶ K × N := x ≫ applyWhere (Row.dom (π₁ ≫ {(K.A, K.A)})) ⟨π₁, π₂ ≫ succ N.U⟩
-- selectRows by an index frame
def sr : I ⟶ K × N := ix ≫ x
-- sum, count (`dimensions`), the integer quotient `sum div length` (by intent; not a mean), min, columnAsVector
def sm : Obj.one ⟶ N := summarize (L (x ≫ π₂) ≫ sum) x
def cn : Obj.one ⟶ Obj.long := count (𝟙 : I ⟶ I) x
def qt : Obj.one ⟶ N := summarize (L (x ≫ π₂) ≫ ⟨sum, length N.U⟩ ≫ Row.div) x
def mn : Obj.one ⟶ N := summarize (L (x ≫ π₂) ≫ Λ «∋» ≫ elems ≫ «at» 0) x
-- max as the last of the sorted set: q's `-1#`, the `rtake` of one (take/rtake project split/rsplit, owner M)
def lst : Obj.one ⟶ N := summarize (L (x ≫ π₂) ≫ Λ «∋» ≫ elems ≫ rtake {((), 1)} ≫ «at» 0) x
def cv : Obj.one ⟶ K.L := summarize (L (x ≫ π₁)) x
-- the pair: rows where both frames have one; `|||` (hstack): none unless the lengths agree
def pr : I ⟶ (K × N) × N := ⟨x, z⟩
def hs : I ⟶ (K × N) × N := hstack (𝟙 : I ⟶ I) x z
def hs3 : I ⟶ (K × N) × N := hstack (𝟙 : I ⟶ I) (Take (𝟙 : I ⟶ I) {((), 3)} x) z
-- impute, recode, recode with default
def imp : I ⟶ N := w ≫ [{((), 0)}, 𝟙]
def rec : I ⟶ N := x ≫ π₁ ≫ code
def recd : I ⟶ N := x ≫ π₁ ≫ tot code ≫ [{((), 0)}, 𝟙]
-- over: each row with its key's sum, B 5+5+1, A 3+7+3, C 1+2
def ov : I ⟶ (K × N) × N := over π₁ (L (x ≫ π₂) ≫ sum) x
-- contains `A B` (rows 0 and 2), length
def ct : I ⟶ I := Row.dom (c ≫ contains {([K.A, K.B], [K.A, K.B])})
def cl : I ⟶ N := c ≫ length N.U
-- reduce by a given `arith`: `max` from 0 over 5 3 5 1 7 2 1 3
def mx : Obj.one ⟶ N := summarize (L (x ≫ π₂) ≫ ⦇{((), 0)}, Row.max⦈) x
-- arith verbs: `v div 2`, `v mod 2`; `and`, `or`, `not` of tests as `⊓`, `⊔`, `-` of coreflexives
def dv : I ⟶ N := x ≫ π₂ ≫ ⟨𝟙, (⊤ : N ⟶ Obj.one) ≫ {((), 2)}⟩ ≫ Row.div
def md : I ⟶ N := x ≫ π₂ ≫ ⟨𝟙, (⊤ : N ⟶ Obj.one) ≫ {((), 2)}⟩ ≫ Row.mod
def fa : I ⟶ K × N := filterBy (𝟙 : I ⟶ I) (Row.dom (π₁ ≫ {(K.A, K.A)}) ⊓ Row.dom (π₂ ≫ big)) x
def fo : I ⟶ K × N := filterBy (𝟙 : I ⟶ I) (Row.dom (π₁ ≫ {(K.C, K.C)}) ⊔ Row.dom (π₂ ≫ seven)) x
def fn : I ⟶ K × N := filterBy (𝟙 : I ⟶ I) (𝟙 - Row.dom (π₂ ≫ big)) x

#rel_compile prog

#guard (prog.sel.map Tab.toList).toOption ==
  some [(0, K.B), (1, K.A), (2, K.B), (3, K.C), (4, K.A), (5, K.C), (6, K.B), (7, K.A)]
#guard (prog.app.map Tab.toList).toOption == some [(0, (K.B, 10)), (1, (K.A, 6)), (2, (K.B, 10)), (3, (K.C, 2)),
  (4, (K.A, 14)), (5, (K.C, 4)), (6, (K.B, 2)), (7, (K.A, 6))]
#guard (prog.der.map Tab.toList).toOption == some [(0, ((K.B, 5), 10)), (1, ((K.A, 3), 6)), (2, ((K.B, 5), 10)),
  (3, ((K.C, 1), 2)), (4, ((K.A, 7), 14)), (5, ((K.C, 2), 4)), (6, ((K.B, 1), 2)), (7, ((K.A, 3), 6))]
#guard (prog.aw.map Tab.toList).toOption == some [(0, (K.B, 5)), (1, (K.A, 4)), (2, (K.B, 5)), (3, (K.C, 1)),
  (4, (K.A, 8)), (5, (K.C, 2)), (6, (K.B, 1)), (7, (K.A, 4))]
#guard (prog.sr.map Tab.toList).toOption == some [(0, (K.C, 1)), (1, (K.B, 5)), (2, (K.C, 1))]
#guard (prog.sm.map Tab.toList).toOption == some [((), 27)]
#guard (prog.cn.map Tab.toList).toOption == some [((), 8)]
#guard (prog.qt.map Tab.toList).toOption == some [((), 3)]
#guard (prog.mn.map Tab.toList).toOption == some [((), 1)]
#guard (prog.lst.map Tab.toList).toOption == some [((), 7)]
#guard (prog.cv.map Tab.toList).toOption == some [((), [K.B, K.A, K.B, K.C, K.A, K.C, K.B, K.A])]
#guard (prog.pr.map Tab.toList).toOption == some [(0, ((K.B, 5), 1)), (1, ((K.A, 3), 2)), (2, ((K.B, 5), 3))]
#guard (prog.hs.map Tab.toList).toOption == some []
#guard (prog.hs3.map Tab.toList).toOption == some [(0, ((K.B, 5), 1)), (1, ((K.A, 3), 2)), (2, ((K.B, 5), 3))]
#guard (prog.imp.map Tab.toList).toOption == some [(0, 5), (1, 0), (2, 3)]
#guard (prog.rec.map Tab.toList).toOption == some [(0, 2), (1, 1), (2, 2), (4, 1), (6, 2), (7, 1)]
#guard (prog.recd.map Tab.toList).toOption == some [(0, 2), (1, 1), (2, 2), (3, 0), (4, 1), (5, 0), (6, 2), (7, 1)]
#guard (prog.ov.map Tab.toList).toOption == some [(0, ((K.B, 5), 11)), (1, ((K.A, 3), 13)), (2, ((K.B, 5), 11)),
  (3, ((K.C, 1), 3)), (4, ((K.A, 7), 13)), (5, ((K.C, 2), 3)), (6, ((K.B, 1), 11)), (7, ((K.A, 3), 13))]
#guard (prog.ct.map Tab.toList).toOption == some [(0, 0), (2, 2)]
#guard (prog.cl.map Tab.toList).toOption == some [(0, 3), (1, 2), (2, 3)]
#guard (prog.mx.map Tab.toList).toOption == some [((), 7)]
#guard (prog.dv.map Tab.toList).toOption == some [(0, 2), (1, 1), (2, 2), (3, 0), (4, 3), (5, 1), (6, 0), (7, 1)]
#guard (prog.md.map Tab.toList).toOption == some [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 0), (6, 1), (7, 1)]
#guard (prog.fa.map Tab.toList).toOption == some [(0, (K.A, 3)), (1, (K.A, 7)), (2, (K.A, 3))]
#guard (prog.fo.map Tab.toList).toOption == some [(0, (K.C, 1)), (1, (K.A, 7)), (2, (K.C, 2))]
#guard (prog.fn.map Tab.toList).toOption == some [(0, (K.C, 1)), (1, (K.C, 2)), (2, (K.B, 1))]

/-! `pow` (DataHaskell `x ^ i`, `i` an `Int`): the column expression `⟨c $ F, i $ F⟩ ≫ xexp`, the exponent a literal or
    a column; libm `pow` is exact on these, a negative base with an integer exponent included. `fround` (Haskell's
    `round`: half to even, float to integral): the row `round : F ⟶ L`. A cast integer base is its own definition
    (`af`, `vf`): `#rel_compile` reads an inline `⟨a ≫ $, …⟩ ≫ xexp` at `a`'s `i64` ("xexp runs on objects of f32, f64
    only"). -/
namespace Num

abbrev F : Obj := .atom .f64
abbrev L : Obj := Obj.long

def a : I ⟶ L := {(0, -2), (1, 3), (2, 0), (3, 1)}
def e : I ⟶ L := {(0, 3), (1, 2), (2, 0), (3, 5)}
def b : I ⟶ F := {(0, 1.5), (1, -0.5), (2, 4.0)}
def three : I ⟶ L := (⊤ : I ⟶ Obj.one) ≫ {((), 3)}
def p3 : I ⟶ F := ⟨b, (⊤ : I ⟶ Obj.one) ≫ {((), 2.0)}⟩ ≫ Row.xexp
def p4 : I ⟶ F := ⟨b, e ≫ (Row.«$» : L ⟶ F)⟩ ≫ Row.xexp
-- a cast integer base: by a literal, by a column; `v^v` derived on the fixture, `v = 5 3 5 1 7 2 1 3`
def af : I ⟶ F := a ≫ (Row.«$» : L ⟶ F)
def pa : I ⟶ F := ⟨af, three ≫ (Row.«$» : L ⟶ F)⟩ ≫ Row.xexp
def pe : I ⟶ F := ⟨af, e ≫ (Row.«$» : L ⟶ F)⟩ ≫ Row.xexp
def vf : I ⟶ F := x ≫ π₂ ≫ (Row.«$» : N ⟶ F)
def pv : I ⟶ (K × N) × F := ⟨x, ⟨vf, vf⟩ ≫ Row.xexp⟩
def rc : I ⟶ F := {(0, 0.5), (1, 1.5), (2, 2.5), (3, -0.5), (4, -1.5), (5, 2.4), (6, 2.6), (7, -2.6)}
def cr : I ⟶ L := rc ≫ Row.round
-- derive `round v` on a frame whose `v` is `f64`
def y : I ⟶ K × F := {(0, (K.A, 2.5)), (1, (K.B, -2.6)), (2, (K.C, 3.5))}
def yr : I ⟶ (K × F) × L := y ≫ ⟨𝟙, π₂ ≫ Row.round⟩

#rel_compile prog

-- by hand: `1.5^2 = 2.25`, `(-0.5)^2 = 0.25`, `1.5^3 = 3.375`, `4^0 = 1`
#guard (prog.p3.map Tab.toList).toOption == some [(0, 2.25), (1, 0.25), (2, 16.0)]
#guard (prog.p4.map Tab.toList).toOption == some [(0, 3.375), (1, 0.25), (2, 1.0)]
-- by hand: `(-2)^3 = -8`, `3^3 = 27`, `0^3 = 0`; `3^2 = 9`, `0^0 = 1`, `1^5 = 1`; `5^5 = 3125`, `7^7 = 823543`
#guard (prog.pa.map Tab.toList).toOption == some [(0, -8.0), (1, 27.0), (2, 0.0), (3, 1.0)]
#guard (prog.pe.map Tab.toList).toOption == some [(0, -8.0), (1, 9.0), (2, 1.0), (3, 1.0)]
#guard (prog.pv.map Tab.toList).toOption == some [(0, ((K.B, 5), 3125.0)), (1, ((K.A, 3), 27.0)),
  (2, ((K.B, 5), 3125.0)), (3, ((K.C, 1), 1.0)), (4, ((K.A, 7), 823543.0)), (5, ((K.C, 2), 4.0)),
  (6, ((K.B, 1), 1.0)), (7, ((K.A, 3), 27.0))]
-- ties `0.5 1.5 2.5 -0.5 -1.5` to the even `0 2 2 -0 -2` (`-0` is the `i64` `0`), `2.4 2.6 -2.6` to `2 3 -3`
#guard (prog.cr.map Tab.toList).toOption == some [(0, 0), (1, 2), (2, 2), (3, 0), (4, -2), (5, 2), (6, 3), (7, -3)]
#guard (prog.yr.map Tab.toList).toOption == some [(0, ((K.A, 2.5), 2)), (1, ((K.B, -2.6), -3)), (2, ((K.C, 3.5), 4))]

end Num

end Rel.Lang.TestFrameCols
