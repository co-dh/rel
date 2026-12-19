module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! The kernel's value verbs of §b on pairs of numbers, each `Alg.arith` with its opcode: a result outside the
    declared object has no row (`minus` below `0`, as `succ` at the top), nor a zero divisor. The old file's
    `test e₁ = e₂` rows on these fixtures are `#guard`s comparing both sides as sets (`doc/rel-lean-subset.zh.typ`,
    `test e = f` → `#guard`). Not ported: `arithLifted` (a family `Fm : J ⟶ K×N` given to `f(S : K ⟶ N)`, §e lifting,
    which a Lean def has no form for), the `errAt` row and `trips` (they read the `rel_program` text front end). -/

namespace Rel.Lang.Test.Arith
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 20
def w : N × N ⟶ N × N := {((7, 2), (7, 2)), ((2, 7), (2, 7)), ((7, 0), (7, 0)), ((3, 5), (3, 5))}
def wPlus : N × N ⟶ N := w ≫ plus
def wTimes : N × N ⟶ N := w ≫ Row.times
def wMinus : N × N ⟶ N := w ≫ minus
def wDiv : N × N ⟶ N := w ≫ Row.div
def wMod : N × N ⟶ N := w ≫ Row.mod
def wMax : N × N ⟶ N := w ≫ Row.max
def wMin : N × N ⟶ N := w ≫ Row.min
/-- the pairs of `N` with a divisor other than `0` -/
def D : N × N ⟶ N × N := dom ((N.U × N.U) ≫ Row.div)
/-- `a = b·div + mod` -/
def euclid : N × N ⟶ N := D ≫ pair (pair π₂ Row.div ≫ Row.times) Row.mod ≫ plus
def first : N × N ⟶ N := D ≫ π₁
/-- `mod < b` -/
def modB : N × N ⟶ N × N := D ≫ pair Row.mod π₂
def modLt : N × N ⟶ N × N := D ≫ pair Row.mod π₂ ≫ (𝟙 ⊓ π₁ ≫ «<» N.U ≫ π₂°)

/-- B&dM's digits of a number (`val_converse_eq`): `op°`, the converse of `op(n,d) = 10n+d` on a digit `d`, taken
    from `107` once a round until it reaches `0`, each digit put on the front of the list. The rounds `K` hold no number
    of `N`. The old seed `x⟨𝟙,nil⟩` from `x : N ⟶ N` is the constant `(107, [])` from `1`. -/
abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 199
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 200 203
def ten : M ⟶ M := (⊤ : M ⟶ M) ≫ {(10, 10)}
def dg : M ⟶ M := dom («<» M.U ≫ ({(10, 10)} : M ⟶ M))
def op : M × M ⟶ M := pair (pair π₁ (π₁ ≫ ten) ≫ Row.times) (π₂ ≫ dg) ≫ plus
def x : Obj.one ⟶ M := {((), 107)}
def r : Obj.one ⟶ K.L := Λ (⊤ : Obj.one ⟶ K) ≫ elems
def nz : M ⟶ M := M.U - {(0, 0)}
def step : M × M.L ⟶ M × M.L :=
  pair (π₁ ≫ {(0, 0)}) π₂ ⊔ pair (π₁ ≫ nz ≫ op° ≫ π₁) (pair (π₁ ≫ nz ≫ op° ≫ π₂) π₂ ≫ cons)
def ds : Obj.one ⟶ M.L := r ≫ ⦇x ≫ pair 𝟙 nil, π₁ ≫ step⦈ ≫ π₂

/-- The arrays `As` over `X` of length at most 2. The old tests `As⦇R⦈ = As` for `R = [nil, snoc]` are the fold's
    reflection law (`⦇nil, snoc⦈ = 𝟙`), so they are not kept. -/
abbrev X : Obj := Obj.long
def X.U : X ⟶ X := range 0 1
def As : X.L ⟶ X.L :=
  ran (Λ (⊤ : Obj.one ⟶ X) ≫ elems ≫ (⦇(⊤ : Obj.one ⟶ Obj.one) ≫ nil, (π₁ ⊔ pair π₁ ⊤ ≫ snoc : X.L × X ⟶ X.L)⦈ : X.L ⟶ X.L))

/--
warning: #rel_compile: no `Rel.Lang.Test.Arith.wPlus.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.wTimes.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.wMinus.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.wDiv.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.wMod.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.wMax.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.wMin.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.D.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.euclid.den`: simp leaves the run term's side with [Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.first.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.modB.den`: simp leaves the run term's side with [Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.modLt.den`: simp leaves the run term's side with [Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.ten.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Rel.Obj.atom]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.op.den`: simp leaves the run term's side with [Rel.Obj.prod]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.r.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.step.den`: simp leaves the run term's side with [Rel.Obj.arr]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.ds.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.Arith.As.den`: simp leaves the run term's side with [Rel.Lang.nilDen, Rel.Core.Rel.corefl, And, Int.le, OfNat.ofNat, Int, instOfNat, Int64.toInt, HAppend.hAppend, instHAppendOfAppend, List.instAppend, List.nil]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.wPlus.map Tab.toList).toOption == some [((2, 7), 9), ((3, 5), 8), ((7, 0), 7), ((7, 2), 9)]
#guard (prog.wTimes.map Tab.toList).toOption == some [((2, 7), 14), ((3, 5), 15), ((7, 0), 0), ((7, 2), 14)]
#guard (prog.wMinus.map Tab.toList).toOption == some [((7, 0), 7), ((7, 2), 5)]
#guard (prog.wDiv.map Tab.toList).toOption == some [((2, 7), 0), ((3, 5), 0), ((7, 2), 3)]
#guard (prog.wMod.map Tab.toList).toOption == some [((2, 7), 2), ((3, 5), 3), ((7, 2), 1)]
#guard (prog.wMax.map Tab.toList).toOption == some [((2, 7), 7), ((3, 5), 5), ((7, 0), 7), ((7, 2), 7)]
#guard (prog.wMin.map Tab.toList).toOption == some [((2, 7), 2), ((3, 5), 3), ((7, 0), 0), ((7, 2), 2)]
-- `a = b·div + mod` and `mod < b` on every pair of `N` with a divisor other than `0`: 21 · 20 pairs
#guard (prog.D.map (·.toList.length)).toOption == some 420
#guard (do pure ((← prog.euclid.map Tab.toList).isPerm (← prog.first.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.modB.map Tab.toList).isPerm (← prog.modLt.map Tab.toList))).toOption == some true
#guard (prog.ds.map Tab.toList).toOption == some [((), [1, 0, 7])]
-- the arrays over `X = {0, 1}` of length at most 2
#guard (prog.As.map (·.toList.length)).toOption == some 7

end Rel.Lang.Test.Arith
