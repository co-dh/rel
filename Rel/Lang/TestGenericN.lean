module   public import Rel.Programs.FrameJoinCalc public meta import Rel.Programs.FrameJoinCalc public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! Generic definitions whose bodies hold a row with a `dfn` (`length`, `sum`), directly, through another generic
    definition, and inside `L(…)`, `Λ(…)`, `agg`, instantiated at the unbounded number object `N` (universe `𝟙`) and
    at the universe `P.U = 0…15` on `long`. A relation argument that needs keys (`π₁`, `π₂`, `𝟙`) runs bounded by what the
    body composes it with (`filterJust`, `filterNothing`, `filterBy`, `innerJoin` of `Rel.Programs.FrameCalc` and
    `Rel.Programs.FrameJoinCalc`). `K = {A,B,C}` as the codes `0 1 2`. Each old `test` is a definition and a
    `#guard` on its rows worked by hand. -/

open Rel Rel.Prog Rel.Prelude Rel.Programs.FrameCalc Rel.Programs.FrameJoinCalc

namespace Rel.Lang.TestGenericN

def lenL {A : Obj} (U : Obj.long ⟶ Obj.long) (x : Obj.one ⟶ A.L) : Obj.one ⟶ Obj.long := x ≫ length U
def lenL2 {A : Obj} (U : Obj.long ⟶ Obj.long) (x : Obj.one ⟶ A.L) : Obj.one ⟶ Obj.long := lenL U x
def sm (x : Obj.long ⟶ Obj.long) : Obj.one ⟶ Obj.long := summarize (L x ≫ sum) x
def len2 {B : Obj} (U : Obj.long ⟶ Obj.long) (x : Obj.long ⟶ B) : Obj.one ⟶ Obj.long := agg (Row.dom x ≫ (⊤ : Obj.long ⟶ Obj.one))° (length U)
def rk (U : Obj.long ⟶ Obj.long) (p : Obj.long ⟶ Obj.long) : Obj.long ⟶ Obj.long := p ≫ Λ ((«<» U)° ≫ p) ≫ Row.elems ≫ length U

abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev N : Obj := Obj.long
abbrev P : Obj := Obj.long
def P.U : P ⟶ P := range 0 15

def xsN : Obj.one ⟶ N.L := {((), [5, 0, 7, 0])}
def xN : N ⟶ N := {(0, 5), (1, 0), (2, 7), (3, 0)}
def yN : N ⟶ N := {(0, 9), (1, 9)}
def pN : N ⟶ N := {(2, 2), (5, 5), (7, 7), (9, 9)}
def t4N : Obj.one ⟶ N := lenL 𝟙 xsN
def t4bN : Obj.one ⟶ N := lenL2 𝟙 xsN
def smxN : Obj.one ⟶ N := sm xN
def smyN : Obj.one ⟶ N := sm yN
def len2N : Obj.one ⟶ N := len2 𝟙 xN
def cntN : Obj.one ⟶ N := count 𝟙 xN
def rkN : N ⟶ N := rk 𝟙 pN
def pxN : N ⟶ K × N := {(0, (1, 5)), (1, (0, 3)), (2, (1, 5)), (3, (2, 1))}
def pxnN : N ⟶ K × (Obj.one + N) := pair (pxN ≫ π₁) (Row.dom pxN ≫ tot ({(0, 5), (2, 5)} : N ⟶ N))
def pyN : N ⟶ K × N := {(0, (0, 9)), (1, (2, 8))}
def fjN : N ⟶ K × N := filterJust 𝟙 π₂ pxnN ≫ pair π₁ (π₂ ≫ inr°)
def fnN : N ⟶ K := filterNothing 𝟙 π₂ pxnN ≫ π₁
def fbN : N ⟶ K × N := filterBy 𝟙 (Row.dom (π₂ ≫ ({(3, 3), (5, 5)} : N ⟶ N))) pxN
def ijN : N ⟶ (K × N) × (K × N) := innerJoin 𝟙 π₁ π₁ pxN pyN
def qN : N ⟶ N := {(1, 5), (2, 2)}
def qmN : N ⟶ N := ran (qN ⊓ 𝟙)
def qdN : N ⟶ N := ran (qN - 𝟙)

-- the bounded positions as the universe argument `P.U` on `long`: `#rel_compile` refuses an object `P` other
-- than `long` where a frame verb takes positions ('x : long ⟶ B' given P ⟶ P)
def xsB : Obj.one ⟶ N.L := {((), [5, 0, 7, 0])}
def xB : N ⟶ N := {(0, 5), (1, 0), (2, 7), (3, 0)}
def yB : N ⟶ N := {(0, 9), (1, 9)}
def pB : N ⟶ N := {(2, 2), (5, 5), (7, 7), (9, 9)}
def t4B : Obj.one ⟶ N := lenL P.U xsB
def t4bB : Obj.one ⟶ N := lenL2 P.U xsB
def smxB : Obj.one ⟶ N := sm xB
def smyB : Obj.one ⟶ N := sm yB
def len2B : Obj.one ⟶ N := len2 P.U xB
def cntB : Obj.one ⟶ N := count P.U xB
def rkB : N ⟶ N := rk P.U pB
def pxB : N ⟶ K × N := {(0, (1, 5)), (1, (0, 3)), (2, (1, 5)), (3, (2, 1))}
def pxnB : N ⟶ K × (Obj.one + N) := pair (pxB ≫ π₁) (Row.dom pxB ≫ tot ({(0, 5), (2, 5)} : N ⟶ N))
def pyB : N ⟶ K × N := {(0, (0, 9)), (1, (2, 8))}
def fjB : N ⟶ K × N := filterJust P.U π₂ pxnB ≫ pair π₁ (π₂ ≫ inr°)
def fnB : N ⟶ K := filterNothing P.U π₂ pxnB ≫ π₁
def fbB : N ⟶ K × N := filterBy P.U (Row.dom (π₂ ≫ ({(3, 3), (5, 5)} : N ⟶ N))) pxB
def ijB : N ⟶ (K × N) × (K × N) := innerJoin P.U π₁ π₁ pxB pyB
def qB : N ⟶ N := {(1, 5), (2, 2)}
def qmB : N ⟶ N := ran (qB ⊓ 𝟙)
def qdB : N ⟶ N := ran (qB - 𝟙)

/--
warning: #rel_compile: no `Rel.Lang.TestGenericN.lenL.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.lenL2.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.sm.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.len2.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.rk.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4N.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4bN.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smxN.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smyN.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.len2N.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.cntN.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.rkN.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fjN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fnN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fbN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.ijN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4B.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4bB.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smxB.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smyB.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.len2B.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.cntB.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.rkB.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fjB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fnB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fbB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.ijB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
-/
-- not ported: the old `paramBigT` (a 1000-row frame inside `M = 0…19999`): a frame verb takes positions on `long`,
-- and `#rel_compile` refuses `M` there ("found M, expected long") while `range` on `long` bounds nothing
-- the universe of `M×M` is the product of `M.U` twice; `whole` reads it whole, 4·10⁸ pairs past `crossMax`
abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 19999
def whole : M × M ⟶ M × M := 𝟙

/--
error: #rel_compile: `Rel.Lang.TestGenericN.whole`: rel_program Rel.Lang.TestGenericN.prog.try: whole: cross: 20000 values of the left object by 20000 of the right is 400000000 pairs, past the bound 268435456: a relation on two whole objects (`≤`, `<`, `⊤`) read where nothing bounds it to fewer pairs; meet it with a table (`T ∩ ≤` tests T's pairs only) or compose a smaller table on each side (`K ≤ L`)
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.lenL.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.lenL2.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.sm.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.len2.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.rk.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4N.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4bN.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smxN.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smyN.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.len2N.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.cntN.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.rkN.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fjN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fnN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fbN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.ijN.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4B.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.t4bB.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smxB.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.smyB.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.len2B.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.cntB.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.rkB.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fjB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fnB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.fbB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
---
warning: #rel_compile: no `Rel.Lang.TestGenericN.ijB.den`: simp leaves the run term's side with [Rel.ascDen, Rel.Lang.inDom]
-/
#guard_msgs in
#rel_compile prog

-- by hand: `5 0 7 0` has 4 elements; `x`'s values sum to 5+0+7+0 = 12, `y`'s to 9+9 = 18; `x` has 4 rows; `rk` each element
-- of `p` to the count of elements below it (2 has none, 9 has 2 5 7); `xn` holds a value at rows 0 2 (B,5), the null
-- at 1 3 (A),(C), renumbered 0 1; `x`'s keys B A B C meet `y`'s A C at (1,0), (3,1); `q ⊓ 𝟙` keeps (2,2), `q − 𝟙`
-- keeps (1,5)
#guard (prog.t4N.map Tab.toList).toOption == some [((), 4)]
#guard (prog.t4bN.map Tab.toList).toOption == some [((), 4)]
#guard (prog.smxN.map Tab.toList).toOption == some [((), 12)]
#guard (prog.smyN.map Tab.toList).toOption == some [((), 18)]
#guard (prog.len2N.map Tab.toList).toOption == some [((), 4)]
#guard (prog.cntN.map Tab.toList).toOption == some [((), 4)]
#guard (prog.rkN.map (·.toList.isPerm [(2, 0), (5, 1), (7, 2), (9, 3)])).toOption == some true
#guard (prog.fjN.map (·.toList.isPerm [(0, (1, 5)), (1, (1, 5))])).toOption == some true
#guard (prog.fnN.map (·.toList.isPerm [(0, 0), (1, 2)])).toOption == some true
#guard (prog.fbN.map (·.toList.isPerm [(0, (1, 5)), (1, (0, 3)), (2, (1, 5))])).toOption == some true
#guard (prog.ijN.map (·.toList.isPerm [(0, ((0, 3), (0, 9))), (1, ((2, 1), (2, 8)))])).toOption == some true
#guard (prog.qmN.map Tab.toList).toOption == some [(2, 2)]
#guard (prog.qdN.map Tab.toList).toOption == some [(5, 5)]
#guard (prog.t4B.map Tab.toList).toOption == some [((), 4)]
#guard (prog.t4bB.map Tab.toList).toOption == some [((), 4)]
#guard (prog.smxB.map Tab.toList).toOption == some [((), 12)]
#guard (prog.smyB.map Tab.toList).toOption == some [((), 18)]
#guard (prog.len2B.map Tab.toList).toOption == some [((), 4)]
#guard (prog.cntB.map Tab.toList).toOption == some [((), 4)]
#guard (prog.rkB.map (·.toList.isPerm [(2, 0), (5, 1), (7, 2), (9, 3)])).toOption == some true
#guard (prog.fjB.map (·.toList.isPerm [(0, (1, 5)), (1, (1, 5))])).toOption == some true
#guard (prog.fnB.map (·.toList.isPerm [(0, 0), (1, 2)])).toOption == some true
#guard (prog.fbB.map (·.toList.isPerm [(0, (1, 5)), (1, (0, 3)), (2, (1, 5))])).toOption == some true
#guard (prog.ijB.map (·.toList.isPerm [(0, ((0, 3), (0, 9))), (1, ((2, 1), (2, 8)))])).toOption == some true
#guard (prog.qmB.map Tab.toList).toOption == some [(2, 2)]
#guard (prog.qdB.map Tab.toList).toOption == some [(5, 5)]

end Rel.Lang.TestGenericN
