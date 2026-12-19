module public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The rows `inl°`, `inr°` (the injections' converses) and the case `[R,S] = inl°R ∪ inr°S` they elaborate, on a
    sum with both summands, on one with only left rows, and with either part empty. Expected rows worked by hand. -/

rel_module

namespace Rel.Lang.TestSum
open Rel Rel.Prog

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5
def r : N ⟶ N := {(1, 2), (2, 3)}
def s : N ⟶ N := {(3, 4), (4, 4)}
def il : N ⟶ N + N := r ≫ inl
def ir : N ⟶ N + N := s ≫ inr
def sm : N ⟶ N + N := il ⊔ ir
def f : N ⟶ N := {(2, 0), (3, 1)}
def g : N ⟶ N := {(4, 5)}
def e : N ⟶ N := r ≫ ⊥
def lc : N ⟶ N := sm ≫ inl°
def rc : N ⟶ N := sm ≫ inr°
def lr : N ⟶ N := il ≫ inr°
def rl : N ⟶ N := ir ≫ inl°
def both : N ⟶ N := sm ≫ [f, g]
def rEmpty : N ⟶ N := sm ≫ [e, g]
def sEmpty : N ⟶ N := sm ≫ [f, e]
def lOnly : N ⟶ N := il ≫ [f, g]
def jc : N + N ⟶ N := [f, g]
def whole : N ⟶ N := sm ≫ jc

/--
warning: #rel_compile: no `Rel.Lang.TestSum.jc.den`: simp leaves the run term's side with [Fin, USize.toNat, USize.ofNat, Rel.Core.Rel.graph, Rel.ValsB.row, Bool.false, Rel.Obj.sum, Rel.Obj.atom, Prod.fst, Rel.Vals, Bool, Rel.Lang.Gen.sumV, id, Eq, Option, Rel.QAtomicType, Rel.Obj.band, Option.none, Eq.refl, Rel.Lang.Gen.atom, Rel.QAtomicType.u1, List.cons, Nat, List.nil, Option.isSome, Rel.QAtomicType.width, Bool.true, Rel.Lang.Gen.opt]
---
warning: #rel_compile: no `Rel.Lang.TestSum.whole.den`: simp leaves the run term's side with [Fin, USize.toNat, USize.ofNat, Rel.Core.Rel.graph, Rel.ValsB.row, Bool.false, Rel.Obj.atom, Prod.fst, Rel.Vals, Bool, Rel.Lang.Gen.sumV, id, Eq, Option, Rel.QAtomicType, Rel.Obj.band, Option.none, Eq.refl, Rel.Lang.Gen.atom, Rel.QAtomicType.u1, List.cons, Nat, List.nil, Option.isSome, Rel.QAtomicType.width, Bool.true, Rel.Lang.Gen.opt]
-/
#guard_msgs in
#rel_compile prog

-- by hand: `sm` is `1 ↦ inl 2`, `2 ↦ inl 3`, `3 ↦ inr 4`, `4 ↦ inr 4`. `inl°` keeps the left rows with their payload
-- (`lc` = `r`), `inr°` the right ones (`rc` = `s`); `il` has no right row and `ir` no left one, so `lr`, `rl` are
-- empty. `[f,g]`: `inl 2 ↦ f(2) = 0`, `inl 3 ↦ 1`, `inr 4 ↦ g(4) = 5` twice. With `e = ⊥` in place of `f` only the
-- right rows answer, in place of `g` only the left ones; `il ≫ [f,g]` reads the left part only (its right payload is
-- empty). `jc` is the case closed at the top level, run on `sm`'s values by composition: the same rows as `both`.
#guard (prog.lc.map Tab.toList).toOption == some [(1, 2), (2, 3)]
#guard (prog.rc.map Tab.toList).toOption == some [(3, 4), (4, 4)]
#guard (prog.lr.map Tab.toList).toOption == some []
#guard (prog.rl.map Tab.toList).toOption == some []
#guard (prog.both.map Tab.toList).toOption == some [(1, 0), (2, 1), (3, 5), (4, 5)]
#guard (prog.rEmpty.map Tab.toList).toOption == some [(3, 5), (4, 5)]
#guard (prog.sEmpty.map Tab.toList).toOption == some [(1, 0), (2, 1)]
#guard (prog.lOnly.map Tab.toList).toOption == some [(1, 0), (2, 1)]
#guard (prog.whole.map Tab.toList).toOption == some [(1, 0), (2, 1), (3, 5), (4, 5)]

end Rel.Lang.TestSum
