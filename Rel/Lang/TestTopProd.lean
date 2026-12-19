module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! `⊤` between two bounded neighbours and `×` beside a sum's `𝟙`, at an unbounded `obj N`: `⊤`'s value side runs on
    the range its right neighbour bounds (`GenK.top`, `GenK.id` on either side), and the universe of `N+1` runs on the
    values in demand (`uniPart`). The same rows at a declared finite `F` (the old `topProdFin`'s `N`, its definitions
    suffixed `F`). Expected rows worked by hand. -/

rel_module

namespace Rel.Lang.TestTopProd
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def x : N ⟶ N := {(0, 30), (1, 10), (2, 40), (3, 20)}
def y : N ⟶ N := {(5, 1), (7, 2)}
def J : N ⟶ N := {(0, 5), (2, 6)}
def tt : N ⟶ N + Obj.one := J ≫ inl ⊔ (𝟙 - dom J) ≫ (⊤ : N ⟶ Obj.one) ≫ inr
def tq : N ⟶ N := {(0, 5), (1, 6), (2, 9)}
def vq : N ⟶ N := {(5, 5), (6, 6), (7, 7)}
def t1 : N ⟶ N := dom x ≫ ⊤ ≫ dom y
def t2 : N ⟶ N := dom x ≫ (⊤ : N ⟶ Obj.one) ≫ (⊤ : Obj.one ⟶ N) ≫ dom y
def t3 : N ⟶ N × N := asc 𝟙 (ran ⟨𝟙, x⟩) ≫ (x × 𝟙)
def t4 : N ⟶ N × N := asc 𝟙 (ran ⟨𝟙, dom x ≫ tt⟩) ≫ (x × 𝟙) ≫ (𝟙 × inl°)
def t5 : N ⟶ N := tq ⊓ (⊤ ≫ vq)

abbrev F : Obj := Obj.long
def F.U : F ⟶ F := range 0 99
def xF : F ⟶ F := {(0, 30), (1, 10), (2, 40), (3, 20)}
def yF : F ⟶ F := {(5, 1), (7, 2)}
def JF : F ⟶ F := {(0, 5), (2, 6)}
def ttF : F ⟶ F + Obj.one := JF ≫ inl ⊔ (𝟙 - dom JF) ≫ (⊤ : F ⟶ Obj.one) ≫ inr
def t1F : F ⟶ F := dom xF ≫ ⊤ ≫ dom yF
def t2F : F ⟶ F := dom xF ≫ (⊤ : F ⟶ Obj.one) ≫ (⊤ : Obj.one ⟶ F) ≫ dom yF
def t3F : F ⟶ F × F := asc F.U (ran ⟨𝟙, xF⟩) ≫ (xF × 𝟙)
def t4F : F ⟶ F × F := asc F.U (ran ⟨𝟙, dom xF ≫ ttF⟩) ≫ (xF × 𝟙) ≫ (𝟙 × inl°)

/--
warning: #rel_compile: no `Rel.Lang.TestTopProd.t3.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.TestTopProd.t4.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.TestTopProd.ttF.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.TestTopProd.t1F.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestTopProd.t2F.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestTopProd.t3F.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.TestTopProd.t4F.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom, Fin, USize.toNat, USize.ofNat, Rel.ValsB.row, Bool.false, Rel.Vals, Bool, Rel.Lang.Gen.sumV, id, Option, Rel.QAtomicType, Rel.Obj.band, Option.none, Eq.refl, Rel.Lang.Gen.atom, Rel.QAtomicType.u1, List.cons, Nat, List.nil, Option.isSome, Rel.QAtomicType.width, Rel.Lang.Gen.opt, Rel.Lang.Gen.oneV, Prod.snd]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.t1.map Tab.toList).toOption == some [(0, 5), (0, 7), (1, 5), (1, 7), (2, 5), (2, 7), (3, 5), (3, 7)]
#guard (prog.t2.map Tab.toList).toOption == some [(0, 5), (0, 7), (1, 5), (1, 7), (2, 5), (2, 7), (3, 5), (3, 7)]
#guard (prog.t3.map Tab.toList).toOption == some [(0, (30, 30)), (1, (10, 10)), (2, (40, 40)), (3, (20, 20))]
#guard (prog.t4.map Tab.toList).toOption == some [(0, (30, 5)), (2, (40, 6))]
#guard (prog.t5.map Tab.toList).toOption == some [(0, 5), (1, 6)]
#guard (prog.t1F.map Tab.toList).toOption == some [(0, 5), (0, 7), (1, 5), (1, 7), (2, 5), (2, 7), (3, 5), (3, 7)]
#guard (prog.t2F.map Tab.toList).toOption == some [(0, 5), (0, 7), (1, 5), (1, 7), (2, 5), (2, 7), (3, 5), (3, 7)]
#guard (prog.t3F.map Tab.toList).toOption == some [(0, (30, 30)), (1, (10, 10)), (2, (40, 40)), (3, (20, 20))]
#guard (prog.t4F.map Tab.toList).toOption == some [(0, (30, 5)), (2, (40, 6))]

-- by hand: `dom(x) ⊤ dom(y)` is every key of `x` (0…3) to every key of `y` (5, 7), eight pairs; through the unit
-- `⊤(N,1) ⊤(1,N)` is the same product. `ran⟨𝟙, x⟩` is `(0,30) (1,10) (2,40) (3,20)`, in value order by the distinct
-- first sides, so `asc` numbers them 0…3 and `x × 𝟙` maps `(i, x(i))` to `(x(i), x(i))`. `tt` sends `0 ↦ inl 5`,
-- `2 ↦ inl 6` and the other keys of `x` to `inr`; `asc` numbers `(0,inl 5) (1,inr) (2,inl 6) (3,inr)` 0…3 by the
-- first side, `x × 𝟙` maps the first side by `x`, and `𝟙 × inl°` keeps the `inl` rows: `0 ↦ (30,5)`, `2 ↦ (40,6)`.

end Rel.Lang.TestTopProd
