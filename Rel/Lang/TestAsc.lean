module   public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The row `asc(P)` (q's `asc` of a set: `j ↦` the `j`-th smallest element of `dom P`) and the prelude's `iasc(c)`
    (q's `iasc` of a column: `asc(ran⟨c,dom(c)⟩)π₂`, the positions of `c` in stable ascending order), at a declared
    object and at the unbounded `obj N`. Expected rows worked by hand. -/

rel_module

namespace Rel.Lang.TestAsc
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev Z : Obj := Obj.long
def Z.U : Z ⟶ Z := range (-5) 5
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
abbrev K.A : K.El := 0
abbrev K.B : K.El := 1
def s : N ⟶ N := {(7, 7), (3, 3), (9, 9), (2, 2)}
def a : N ⟶ N := {(0, 7), (1, 3), (2, 7)}
def b : N ⟶ N := {(0, 4), (1, 1), (2, 4), (3, 1), (4, 0)}
def c : N ⟶ Z := {(0, 2), (1, -3), (2, 0), (3, -5), (4, 2)}
def k : N ⟶ K := {(0, K.B), (1, K.A)}
def as : N ⟶ N := asc N.U s
def ia : N ⟶ N := iasc N.U a
def ib : N ⟶ N := iasc N.U b
def ic : N ⟶ N := iasc N.U c
def ik : N ⟶ N := iasc N.U k
-- At the unbounded object (`M`, no universe, the old `ascU`'s `obj N`) a row runs on demand (§a), so each is read at
-- a frame's positions: `asM` at `dom(bM)`'s 0…4, of which `asc(sM)` has 0…3; `iasc(x)` at `dom(x)`, its own domain.
abbrev M : Obj := Obj.long
def sM : M ⟶ M := {(7, 7), (3, 3), (9, 9), (2, 2)}
def aM : M ⟶ M := {(0, 7), (1, 3), (2, 7)}
def bM : M ⟶ M := {(0, 4), (1, 1), (2, 4), (3, 1), (4, 0)}
def cM : M ⟶ M := {(0, 2), (1, -3), (2, 0), (3, -5), (4, 2)}
def asM : M ⟶ M := dom bM ≫ asc 𝟙 sM
def iaM : M ⟶ M := dom aM ≫ iasc 𝟙 aM
def ibM : M ⟶ M := dom bM ≫ iasc 𝟙 bM
def icM : M ⟶ M := dom cM ≫ iasc 𝟙 cM
def p : N ⟶ N := {(0, 1), (1, 2), (2, 0)}
def ip : N ⟶ N := iasc N.U p
def iip : N ⟶ N := iasc N.U (iasc N.U p)
def x : N ⟶ N := {(0, 9), (1, 5), (2, 6)}
def iix : N ⟶ N := iasc N.U (iasc N.U x)
-- keyed off the positions, so `iasc` takes the pairs path (`Tab.iascPairs`)
def aS : N ⟶ N := {(1, 7), (4, 3), (6, 7)}
def iaS : N ⟶ N := iasc N.U aS
-- `asc` is q's sort of a column (the prelude's `iasc ≫ c`), not the numbering of its set: `7 3 7` sorts to `3 7 7`
def sa : N ⟶ N := asc N.U a

/--
warning: #rel_compile: no `Rel.Lang.TestAsc.as.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.ia.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.ib.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.ic.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.ik.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.asM.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.iaM.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.ibM.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.icM.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.ip.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.iip.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.iix.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.iaS.den`: simp leaves the run term's side with [Rel.iascDen]
---
warning: #rel_compile: no `Rel.Lang.TestAsc.sa.den`: simp leaves the run term's side with [Rel.iascDen]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.as.map Tab.toList).toOption == some [(0, 2), (1, 3), (2, 7), (3, 9)]
#guard (prog.ia.map Tab.toList).toOption == some [(0, 1), (1, 0), (2, 2)]
#guard (prog.ib.map Tab.toList).toOption == some [(0, 4), (1, 1), (2, 3), (3, 0), (4, 2)]
#guard (prog.ic.map Tab.toList).toOption == some [(0, 3), (1, 1), (2, 2), (3, 0), (4, 4)]
#guard (prog.ik.map Tab.toList).toOption == some [(0, 1), (1, 0)]
#guard (prog.asM.map Tab.toList).toOption == some [(0, 2), (1, 3), (2, 7), (3, 9)]
#guard (prog.iaM.map Tab.toList).toOption == some [(0, 1), (1, 0), (2, 2)]
#guard (prog.ibM.map Tab.toList).toOption == some [(0, 4), (1, 1), (2, 3), (3, 0), (4, 2)]
#guard (prog.icM.map Tab.toList).toOption == some [(0, 3), (1, 1), (2, 2), (3, 0), (4, 4)]
-- q: p = 1 2 0; <p = 2 0 1 (iasc_perm), <<p = 1 2 0 (iasc_iasc_perm)
#guard (prog.ip.map Tab.toList).toOption == some [(0, 2), (1, 0), (2, 1)]
#guard (prog.iip.map Tab.toList).toOption == some [(0, 1), (1, 2), (2, 0)]
-- q: x = 9 5 6; <<x = 2 0 1 (iasc_iasc)
#guard (prog.iix.map Tab.toList).toOption == some [(0, 2), (1, 0), (2, 1)]
-- `7 3 7` at keys 1 4 6: pairs ascending (3,4) (7,1) (7,6), so 4 1 6
#guard (prog.iaS.map Tab.toList).toOption == some [(0, 4), (1, 1), (2, 6)]
-- `a` is keyed by its positions, so `iasc` answers from one `kasc` (`Tab.iascPos`); `aS` is not
#guard ((prog.a.bind Tab.iascPos).map (·.map Tab.toList)).toOption == some (some [(0, 1), (1, 0), (2, 2)])
#guard (prog.sa.map Tab.toList).toOption == some [(0, 3), (1, 7), (2, 7)]
#guard ((prog.aS.bind Tab.iascPos).map (·.map Tab.toList)).toOption == some none

-- a grade comes back in position order (the row `iasc`), the same relation the prelude text counted; worked
-- by hand: `as`: {7,3,9,2} ascending is 2 3 7 9. `ia`: `7 3 7`, pairs (7,0) (3,1) (7,2) ascending (3,1) (7,0) (7,2),
-- so 1 0 2. `ib`: `4 1 4 1 0`, pairs ascending (0,4) (1,1) (1,3) (4,0) (4,2), so 4 1 3 0 2. `ic`: `2 -3 0 -5 2`,
-- (-5,3) (-3,1) (0,2) (2,0) (2,4), so 3 1 2 0 4. `ik`: `B A`, `K`'s elements in declared order A < B, so 1 0.

end Rel.Lang.TestAsc
