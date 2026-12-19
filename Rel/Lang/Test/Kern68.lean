module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The kernel path, steps T6, T8: `kernT68` uses `inl inr [R,S]` and the folds `⦇e,S⦈`, `⦇e,S⦈ʳ` (on atom, tuple
    and array carriers, a nondeterministic step, a step with no row, an empty demand), and a fold given a family
    (`pF`, the fibres of `p` by `fam`/`fib`), and the rows `prefix`, `suffix` (`pr`, `su`). `x` holds an empty cell and
    the cell `1 2` twice; `sm` a left summand from the empty `z`. Each old `test e = literal` is the literal as a
    definition `eE`, compared by value as a set. -/

rel_module

namespace Rel.Lang.Test.kernT68
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
def r : N ⟶ N := {(1, 2), (2, 3), (3, 3)}
def s : N ⟶ N := {(2, 1), (3, 4), (3, 3)}
def w : N ⟶ N × N := {(1, (1, 2)), (2, (3, 4)), (3, (5, 5))}
def x : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [1, 2]), (5, [2, 2])}
def z : N ⟶ N := r ≫ ⊥
def zr : Obj.one ⟶ N := {((), 0)}
def il : N ⟶ N + N := r ≫ inl
def ir : N ⟶ N + N := s ≫ inr
def sm : N ⟶ N + N := il ⊔ ir ⊔ z ≫ inl
def j1 : N ⟶ N := sm ≫ [r°, s]
def j2 : N ⟶ N × N := sm ≫ [w, ⟨𝟙, 𝟙⟩]
def j3 : N ⟶ N := sm ≫ [⊥, 𝟙]
def f1 : N ⟶ N := x ≫ ⦇zr, plus⦈
def f2 : N ⟶ N := x ≫ ⦇zr, π₂ ⊔ π₁⦈
def f3 : N ⟶ N := x ≫ ⦇zr, π₁ ⊔ π₂⦈ʳ
def f4 : N ⟶ N.L := x ≫ ⦇nil, snoc ⊔ π₁⦈
def f5 : N ⟶ N.L := x ≫ ⦇nil, ⟨π₂, π₁⟩ ≫ cons⦈
def f6 : N ⟶ N.L := x ≫ ⦇nil, cons⦈ʳ
def f7 : N ⟶ N × N := x ≫ ⦇⟨zr, zr⟩, ⟨⟨π₁ ≫ π₁, π₂⟩ ≫ plus, π₁ ≫ π₂ ≫ succ N.U⟩⦈
def f8 : N ⟶ N := x ≫ ⦇zr, ⊥⦈
def f9 : N ⟶ N := z ≫ x ≫ ⦇zr, plus⦈
def p (R : N ⟶ N) : N ⟶ N := ran (x ≫ ⦇zr, π₁ ⊔ π₂ ≫ R⦈)
def Fm : K ⟶ N × N := {(0, (1, 2)), (0, (2, 3)), (1, (3, 3)), (2, (1, 1))}
def pF : K ⟶ N × N := fam fun k => p (fib Fm k)
def pr : N ⟶ N.L := x ≫ «prefix»
def su : N ⟶ N.L := x ≫ suffix
-- a sum side read by its two summands, `[𝟙,𝟘]` and `[𝟘,𝟙]`, since a literal writes no `inl`/`inr`
def il1 : N ⟶ N := il ≫ [𝟙, ⊥]
def il2 : N ⟶ N := il ≫ [⊥, 𝟙]
def ir1 : N ⟶ N := ir ≫ [𝟙, ⊥]
def ir2 : N ⟶ N := ir ≫ [⊥, 𝟙]
def sm1 : N ⟶ N := sm ≫ [𝟙, ⊥]
def sm2 : N ⟶ N := sm ≫ [⊥, 𝟙]
-- the rows worked by hand from each definition's relations, not read from a run: left summands by `r°`, right ones by
-- `s` (`j1`); the sum `3+1+2 = 6` is not in `N = 0…5`, so `1` has no row (`f1`); each step keeps the accumulator or
-- takes the element (`f2`, `f3`); every subsequence (`f4`); the reverse (`f5`); (sum, length), `1`'s sum 6 not in `N`
-- (`f7`); `p(R)` is the identity on `{0} ∪ R({1,2,3})`, the elements of `x` being `1 2 3` (`pF`)
def rE : N ⟶ N := {(1, 2), (2, 3), (3, 3)}
def sE : N ⟶ N := {(2, 1), (3, 4), (3, 3)}
def wE : N ⟶ N × N := {(1, (1, 2)), (2, (3, 4)), (3, (5, 5))}
def xE : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [1, 2]), (5, [2, 2])}
def zrE : Obj.one ⟶ N := {((), 0)}
def il1E : N ⟶ N := {(1, 2), (2, 3), (3, 3)}
def ir2E : N ⟶ N := {(2, 1), (3, 4), (3, 3)}
def sm1E : N ⟶ N := {(1, 2), (2, 3), (3, 3)}
def sm2E : N ⟶ N := {(2, 1), (3, 4), (3, 3)}
def j1E : N ⟶ N := {(1, 1), (2, 2), (2, 3), (3, 2), (3, 3), (3, 4)}
def j2E : N ⟶ N × N := {(1, (3, 4)), (2, (5, 5)), (2, (1, 1)), (3, (5, 5)), (3, (4, 4)), (3, (3, 3))}
def j3E : N ⟶ N := {(2, 1), (3, 4), (3, 3)}
def f1E : N ⟶ N := {(2, 0), (3, 3), (4, 3), (5, 4)}
def f2E : N ⟶ N := {(1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 2)}
def f3E : N ⟶ N := {(1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 2)}
def f4E : N ⟶ N.L := {(1, []), (1, [3]), (1, [1]), (1, [2]), (1, [3, 1]), (1, [3, 2]), (1, [1, 2]), (1, [3, 1, 2]), (2, []), (3, []), (3, [1]), (3, [2]), (3, [1, 2]), (4, []), (4, [1]), (4, [2]), (4, [1, 2]), (5, []), (5, [2]), (5, [2, 2])}
def f5E : N ⟶ N.L := {(1, [2, 1, 3]), (2, []), (3, [2, 1]), (4, [2, 1]), (5, [2, 2])}
def f6E : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [1, 2]), (5, [2, 2])}
def f7E : N ⟶ N × N := {(2, (0, 0)), (3, (3, 2)), (4, (3, 2)), (5, (4, 2))}
def f8E : N ⟶ N := {(2, 0)}
def FmE : K ⟶ N × N := {(0, (1, 2)), (0, (2, 3)), (1, (3, 3)), (2, (1, 1))}
def pFE : K ⟶ N × N := {(0, (0, 0)), (0, (2, 2)), (0, (3, 3)), (1, (0, 0)), (1, (3, 3)), (2, (0, 0)), (2, (1, 1))}
def prE : N ⟶ N.L := {(1, []), (1, [3]), (1, [3, 1]), (1, [3, 1, 2]), (2, []), (3, []), (3, [1]), (3, [1, 2]), (4, []), (4, [1]), (4, [1, 2]), (5, []), (5, [2]), (5, [2, 2])}
def suE : N ⟶ N.L := {(1, [3, 1, 2]), (1, [1, 2]), (1, [2]), (1, []), (2, []), (3, [1, 2]), (3, [2]), (3, []), (4, [1, 2]), (4, [2]), (4, []), (5, [2, 2]), (5, [2]), (5, [])}

/--
warning: #rel_compile: no `Rel.Lang.Test.kernT68.f1.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.f4.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.f5.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.f6.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.f7.den`: simp leaves both sides with the same constants, arranged differently
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.f9.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.pF.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Obj.arr, Rel.Lang.foldIDen, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.pr.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.true]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT68.su.den`: simp leaves the run term's side with [Rel.Lang.splitDen, Bool.false]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.r.map Tab.toList).isPerm (← prog.rE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.s.map Tab.toList).isPerm (← prog.sE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.w.map Tab.toList).isPerm (← prog.wE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.x.map Tab.toList).isPerm (← prog.xE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.zr.map Tab.toList).isPerm (← prog.zrE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.il1.map Tab.toList).isPerm (← prog.il1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.ir2.map Tab.toList).isPerm (← prog.ir2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.sm1.map Tab.toList).isPerm (← prog.sm1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.sm2.map Tab.toList).isPerm (← prog.sm2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.j1.map Tab.toList).isPerm (← prog.j1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.j2.map Tab.toList).isPerm (← prog.j2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.j3.map Tab.toList).isPerm (← prog.j3E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f1.map Tab.toList).isPerm (← prog.f1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f2.map Tab.toList).isPerm (← prog.f2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f3.map Tab.toList).isPerm (← prog.f3E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f4.map Tab.toList).isPerm (← prog.f4E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f5.map Tab.toList).isPerm (← prog.f5E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f6.map Tab.toList).isPerm (← prog.f6E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f7.map Tab.toList).isPerm (← prog.f7E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.f8.map Tab.toList).isPerm (← prog.f8E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.Fm.map Tab.toList).isPerm (← prog.FmE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pF.map Tab.toList).isPerm (← prog.pFE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.pr.map Tab.toList).isPerm (← prog.prE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.su.map Tab.toList).isPerm (← prog.suE.map Tab.toList))).toOption == some true
#guard (prog.z.map Tab.toList).toOption == some []
#guard (prog.il2.map Tab.toList).toOption == some []
#guard (prog.ir1.map Tab.toList).toOption == some []
#guard (prog.f9.map Tab.toList).toOption == some []

-- not vacuous: the kernel tables have rows
#guard [prog.j1, prog.j3, prog.f1, prog.f2, prog.f3, prog.f8].all fun d => (d.map (·.n.toNat != 0)).toOption == some true
#guard [prog.j2, prog.f7, prog.pF].all fun d => (d.map (·.n.toNat != 0)).toOption == some true
#guard [prog.f4, prog.f5, prog.f6, prog.pr, prog.su].all fun d => (d.map (·.n.toNat != 0)).toOption == some true

end Rel.Lang.Test.kernT68
