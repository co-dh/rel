module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The kernel path for the rows `inits`, `tails`, `concat`, `filter`, `takewhile` (their `Tab` definitions in
    `Rel/Run/List.lean`): `kernRows5` closed (on `x`, `Ls`) and given a family (`hF`, the fibres of `h` by `fam`/`fib`;
    `filter`, `takewhile` given a family are refused by the expander on both paths: a left fold is not liftable on its own).
    `x` holds an empty cell, a singleton, a repeated element and one array twice;
    `Ls` an empty outer cell, an empty inner cell and one inner array twice; `p`'s keys are `2 4 5`, `z` has none.
    Each old `test e = literal` is the literal as a definition `eE`, compared by value as a set. -/

rel_module

namespace Rel.Lang.Test.kernRows5
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
def x : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [2, 2]), (4, [2, 2]), (5, [4])}
def Ls : N ⟶ N.L.L := {(1, [[1, 2], [], [1, 2]]), (2, []), (3, [[4]]), (4, [[], []])}
def p : N ⟶ N := {(2, 2), (4, 1), (5, 5)}
def z : N ⟶ N := p ≫ ⊥
def i1 : N ⟶ N.L.L := x ≫ inits
def t1 : N ⟶ N.L.L := x ≫ tails
def c1 : N ⟶ N.L := Ls ≫ concat
def c2 : N ⟶ N.L := x ≫ inits ≫ concat
def c3 : N ⟶ N.L := x ≫ tails ≫ concat
def a1 : N ⟶ N.L := x ≫ filter p
def a2 : N ⟶ N.L := x ≫ filter z
def q : N.L ⟶ N.L := dom (x° ≫ p)
def a3 : N ⟶ N.L.L := Ls ≫ filter q
def w1 : N ⟶ N.L := x ≫ takewhile p
def w2 : N ⟶ N.L := x ≫ takewhile z
def w3 : N ⟶ N.L.L := Ls ≫ takewhile q
def Fm : K ⟶ N × N := {(0, (2, 2)), (0, (4, 4)), (1, (3, 3)), (2, (1, 1)), (2, (2, 2))}
def h (R : N ⟶ N) : N ⟶ N.L.L := R ≫ x ≫ tails
def hF : K ⟶ N × N.L.L := fam fun k => h (fib Fm k)
-- the rows worked by hand from each definition's relations, not read from a run: `Λ(prefix)` the prefixes by increasing
-- length, `[]` first; the suffixes by decreasing length, `[]` last; `filter(p)` keeps the elements in `dom(p) = {2,4,5}`,
-- `filter(z)` none; `x°` then `dom(p)`: the cells of `x` at the keys `2 4 5`; `takewhile` the longest prefix whose
-- elements are all in `dom(p)`; `hF` each `k` with `(n, tails(x(m)))` for `(n, m)` in `Fm(k)`
def xE : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [2, 2]), (4, [2, 2]), (5, [4])}
def LsE : N ⟶ N.L.L := {(1, [[1, 2], [], [1, 2]]), (2, []), (3, [[4]]), (4, [[], []])}
def pE : N ⟶ N := {(2, 2), (4, 1), (5, 5)}
def i1E : N ⟶ N.L.L := {(1, [[], [3], [3, 1], [3, 1, 2]]), (2, [[]]), (3, [[], [2], [2, 2]]), (4, [[], [2], [2, 2]]), (5, [[], [4]])}
def t1E : N ⟶ N.L.L := {(1, [[3, 1, 2], [1, 2], [2], []]), (2, [[]]), (3, [[2, 2], [2], []]), (4, [[2, 2], [2], []]), (5, [[4], []])}
def c1E : N ⟶ N.L := {(1, [1, 2, 1, 2]), (2, []), (3, [4]), (4, [])}
def c2E : N ⟶ N.L := {(1, [3, 3, 1, 3, 1, 2]), (2, []), (3, [2, 2, 2]), (4, [2, 2, 2]), (5, [4])}
def c3E : N ⟶ N.L := {(1, [3, 1, 2, 1, 2, 2]), (2, []), (3, [2, 2, 2]), (4, [2, 2, 2]), (5, [4])}
def a1E : N ⟶ N.L := {(1, [2]), (2, []), (3, [2, 2]), (4, [2, 2]), (5, [4])}
def a2E : N ⟶ N.L := {(1, []), (2, []), (3, []), (4, []), (5, [])}
def qE : N.L ⟶ N.L := {([], []), ([2, 2], [2, 2]), ([4], [4])}
def a3E : N ⟶ N.L.L := {(1, [[]]), (2, []), (3, [[4]]), (4, [[], []])}
def w1E : N ⟶ N.L := {(1, []), (2, []), (3, [2, 2]), (4, [2, 2]), (5, [4])}
def w2E : N ⟶ N.L := {(1, []), (2, []), (3, []), (4, []), (5, [])}
def w3E : N ⟶ N.L.L := {(1, []), (2, []), (3, [[4]]), (4, [[], []])}
def FmE : K ⟶ N × N := {(0, (2, 2)), (0, (4, 4)), (1, (3, 3)), (2, (1, 1)), (2, (2, 2))}
def hFE : K ⟶ N × N.L.L := {(0, (2, [[]])), (0, (4, [[2, 2], [2], []])), (1, (3, [[2, 2], [2], []])), (2, (1, [[3, 1, 2], [1, 2], [2], []])), (2, (2, [[]]))}

/--
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.i1.den`: simp leaves the run term's side with [List.map, Nat, List.take, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.t1.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.c1.den`: simp leaves the run term's side with [List.flatten]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.c2.den`: simp leaves the run term's side with [List.map, Nat, List.take, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, List.flatten]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.c3.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length, List.flatten]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.a1.den`: simp leaves the run term's side with [List.filter, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.a2.den`: simp leaves the run term's side with [List.filter, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.a3.den`: simp leaves the run term's side with [List.filter, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.w1.den`: simp leaves the run term's side with [List.takeWhile, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.w2.den`: simp leaves the run term's side with [List.takeWhile, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.w3.den`: simp leaves the run term's side with [List.takeWhile, Decidable.decide, Rel.Lang.inDom, Classical.propDecidable]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.h.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
---
warning: #rel_compile: no `Rel.Lang.Test.kernRows5.hF.den`: simp leaves the run term's side with [List.map, Nat, List.drop, List.range, HAdd.hAdd, instHAdd, instAddNat, List.length]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.x.map Tab.toList).isPerm (← prog.xE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.Ls.map Tab.toList).isPerm (← prog.LsE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.p.map Tab.toList).isPerm (← prog.pE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.i1.map Tab.toList).isPerm (← prog.i1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.t1.map Tab.toList).isPerm (← prog.t1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.c1.map Tab.toList).isPerm (← prog.c1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.c2.map Tab.toList).isPerm (← prog.c2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.c3.map Tab.toList).isPerm (← prog.c3E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.a1.map Tab.toList).isPerm (← prog.a1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.a2.map Tab.toList).isPerm (← prog.a2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.q.map Tab.toList).isPerm (← prog.qE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.a3.map Tab.toList).isPerm (← prog.a3E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.w1.map Tab.toList).isPerm (← prog.w1E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.w2.map Tab.toList).isPerm (← prog.w2E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.w3.map Tab.toList).isPerm (← prog.w3E.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.Fm.map Tab.toList).isPerm (← prog.FmE.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.hF.map Tab.toList).isPerm (← prog.hFE.map Tab.toList))).toOption == some true
#guard (prog.z.map Tab.toList).toOption == some []

-- not vacuous: the kernel tables have rows
#guard [prog.c1, prog.c2, prog.c3, prog.a1, prog.a2, prog.w1, prog.w2].all fun d => (d.map (·.n.toNat != 0)).toOption == some true
#guard [prog.i1, prog.t1, prog.a3, prog.w3].all fun d => (d.map (·.n.toNat != 0)).toOption == some true
#guard (prog.hF.map (·.n.toNat != 0)).toOption == some true

end Rel.Lang.Test.kernRows5
