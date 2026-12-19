module   public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! An operand beside a table runs on that table's sides: `⊓` and `-` hand a table's `dom` and `ran` to the lazy
    operand (`GenK.bound`), and `R × S` in a context whose domain is known runs as `⟨π₁ ≫ R, π₂ ≫ S⟩` on those pairs.
    Expected rows worked by hand. Not ported: `pairBad` (the old run's error text for two unbounded `<`, a
    `rel_program` front-end message) -/

namespace Rel.Lang.TestDemand
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 99
def x : N ⟶ N := {(0, 30), (1, 10), (2, 40), (3, 20)}
def q : N ⟶ N := {(10, 20), (30, 10), (20, 20), (40, 30)}
def t : N ⟶ N := {(0, 1), (1, 2), (2, 3), (0, 3)}
def p : N ⟶ N × N := {(5, (0, 1)), (6, (2, 3))}
def p₂ : N ⟶ N × N := {(5, (0, 10)), (6, (2, 30))}
def qLt : N ⟶ N := q ⊓ «<» N.U
def ltQ : N ⟶ N := «<» N.U ⊓ q
def qLe : N ⟶ N := q ⊓ leq N.U
def qNotLt : N ⟶ N := q - «<» N.U
def tLt : N ⟶ N := t ⊓ (x ≫ «<» N.U ≫ x°)
def ltT : N ⟶ N := (x ≫ «<» N.U ≫ x°) ⊓ t
def tNotLt : N ⟶ N := t - (x ≫ «<» N.U ≫ x°)
def pxx : N ⟶ N × N := p ≫ (x × x)
def pxq : N ⟶ N × N := p₂ ≫ (x × q)

/-! `⟨R, S⟩` relates `a` only where both do, so a table operand (`K`, `c`) runs first and its domain bounds the lazy
    `𝟙` (`GenK.pairK`): the same rows at the unbounded number object (`M`, universe `𝟙`) as at a finite one (`N`). -/
abbrev M : Obj := Obj.long
def K : M ⟶ M := {(1, 7), (3, 5), (3, 8)}
def c : M ⟶ M := {(0, 30), (1, 10), (2, 40), (3, 20)}
def ranK : M × M ⟶ M × M := ran (pair 𝟙 K)
def kFirst : M ⟶ M × M := pair K 𝟙
def kTwice : M ⟶ M × M := K ≫ pair 𝟙 𝟙
def iasc : M ⟶ M := asc 𝟙 (ran (pair c 𝟙)) ≫ π₂
def KF : N ⟶ N := {(1, 7), (3, 5), (3, 8)}
def cF : N ⟶ N := {(0, 30), (1, 10), (2, 40), (3, 20)}
def ranKF : N × N ⟶ N × N := ran (pair 𝟙 KF)
def kFirstF : N ⟶ N × N := pair KF 𝟙
def kTwiceF : N ⟶ N × N := KF ≫ pair 𝟙 𝟙
def iascF : N ⟶ N := asc N.U (ran (pair cF 𝟙)) ≫ π₂

#rel_compile prog

-- by hand: `q ⊓ <` keeps the pairs `a < b` of `q`: `(10,20)` only (`30 > 10`, `20 = 20`, `40 > 30`); `≤` adds
-- `(20,20)`; `q - <` is the other three. `x ≫ < ≫ x°` relates `i` to `j` where `x(i) < x(j)`: of `t`'s pairs only
-- `(1,2)` (`10 < 40`). `p ≫ (x×x)`: `(0,1) ↦ (30,10)`, `(2,3) ↦ (40,20)`; `p₂ ≫ (x×q)`: `(0,10) ↦ (30,20)`,
-- `(2,30) ↦ (40,10)`
#guard (prog.qLt.map (·.toList.isPerm [(10, 20)])).toOption == some true
#guard (prog.ltQ.map (·.toList.isPerm [(10, 20)])).toOption == some true
#guard (prog.qLe.map (·.toList.isPerm [(10, 20), (20, 20)])).toOption == some true
#guard (prog.qNotLt.map (·.toList.isPerm [(30, 10), (20, 20), (40, 30)])).toOption == some true
#guard (prog.tLt.map (·.toList.isPerm [(1, 2)])).toOption == some true
#guard (prog.ltT.map (·.toList.isPerm [(1, 2)])).toOption == some true
#guard (prog.tNotLt.map (·.toList.isPerm [(0, 1), (2, 3), (0, 3)])).toOption == some true
#guard (prog.pxx.map (·.toList.isPerm [(5, (30, 10)), (6, (40, 20))])).toOption == some true
#guard (prog.pxq.map (·.toList.isPerm [(5, (30, 20)), (6, (40, 10))])).toOption == some true
-- by hand: `⟨𝟙, K⟩`'s range is `K`'s three pairs, each to itself; `⟨K, 𝟙⟩` puts `K`'s value first; `K ≫ ⟨𝟙, 𝟙⟩`
-- doubles each value; `ran ⟨c, 𝟙⟩` in value order `(10,1) (20,3) (30,0) (40,2)`, so `asc ≫ π₂` is q's `iasc 30 10 40 20`
#guard (prog.ranK.map (·.toList.isPerm [((1, 7), (1, 7)), ((3, 5), (3, 5)), ((3, 8), (3, 8))])).toOption == some true
#guard (prog.kFirst.map (·.toList.isPerm [(1, (7, 1)), (3, (5, 3)), (3, (8, 3))])).toOption == some true
#guard (prog.kTwice.map (·.toList.isPerm [(1, (7, 7)), (3, (5, 5)), (3, (8, 8))])).toOption == some true
#guard (prog.iasc.map (·.toList.isPerm [(0, 1), (1, 3), (2, 0), (3, 2)])).toOption == some true
#guard (prog.ranKF.map (·.toList.isPerm [((1, 7), (1, 7)), ((3, 5), (3, 5)), ((3, 8), (3, 8))])).toOption == some true
#guard (prog.kFirstF.map (·.toList.isPerm [(1, (7, 1)), (3, (5, 3)), (3, (8, 3))])).toOption == some true
#guard (prog.kTwiceF.map (·.toList.isPerm [(1, (7, 7)), (3, (5, 5)), (3, (8, 8))])).toOption == some true
#guard (prog.iascF.map (·.toList.isPerm [(0, 1), (1, 3), (2, 0), (3, 2)])).toOption == some true

end Rel.Lang.TestDemand
