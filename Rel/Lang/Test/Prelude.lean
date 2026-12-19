module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

rel_module

/-! The prelude (§c) on a repeated element, the empty array, two element objects and arrays of arrays: `perm`,
    `ordered(Q)`, `sort(Q) = perm ordered(Q)`; `merge(Q)`; `cor(R)`. Not ported: the converses `perm°`, `ordered(Q)°`,
    `sort(Q)°`: a converse of a prelude definition compiles to a `Decl`, not a run (`prog.c2 : Decl`). `K = {a,b,c,d}` and `Ch = {p,q}` as
    the codes `0 …`. Each old `print` and spec check is a definition and a `#guard` on its rows worked by hand, compared as
    a set. The type check of the prelude, `prims`, the infix operators (the old parser's precedence), `trips`,
    `readsAll`, `errAt` and `afterErr` went with the old text front end. -/

namespace Rel.Lang.Test.preludeRows
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 3
abbrev Ch : Obj := Obj.long
def Ch.U : Ch ⟶ Ch := range 0 1
def x : K ⟶ N.L := {(0, [3, 1, 2]), (1, [2, 1, 2]), (2, []), (3, [5])}
def pm : K ⟶ N.L := x ≫ perm
def od : K ⟶ N.L := x ≫ ordered (leq N.U)
def st : K ⟶ N.L := x ≫ sort (leq N.U)
def y : K ⟶ Ch.L := {(0, [0, 1, 0]), (1, [])}
def py : K ⟶ Ch.L := y ≫ perm
def z : K ⟶ N.L.L := {(0, [[1, 2], [3], []]), (1, [[], []])}
def pz : K ⟶ N.L.L := z ≫ perm
-- `merge(Q)`: the head of the first side is taken when it is `≤` the second's, or when the second is empty
def mx : Obj.one ⟶ N.L := {((), [1, 3, 5])}
def my : Obj.one ⟶ N.L := {((), [2, 3, 4, 6])}
def m1 : Obj.one ⟶ N.L := ⟨mx, my⟩ ≫ merge (leq N.U)
def m2 : Obj.one ⟶ N.L := ⟨my, mx⟩ ≫ merge (leq N.U)
def m3 : Obj.one ⟶ N.L := ⟨mx, nil⟩ ≫ merge (leq N.U)
-- `cor(R)`: the pairs of `R` as a coreflexive on `A×B`
abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range 0 3
def cp : M × M ⟶ M × M := ({((1, 2), (1, 2)), ((2, 1), (2, 1)), ((3, 3), (3, 3))} : M × M ⟶ M × M) ≫ cor (leq M.U)

/--
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.pm.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.od.den`: simp leaves the run term's side with [Rel.Lang.nilDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.st.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.py.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.pz.den`: simp leaves the run term's side with [Rel.Lang.nilDen, HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.m1.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.m2.den`: simp leaves the run term's side with [List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.preludeRows.m3.den`: simp leaves the run term's side with [Rel.Lang.nilDen, List.merge, Decidable.decide, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.pm.map (·.toList.isPerm [(0, [3, 1, 2]), (0, [3, 2, 1]), (0, [1, 3, 2]), (0, [1, 2, 3]), (0, [2, 3, 1]),
  (0, [2, 1, 3]), (1, [2, 1, 2]), (1, [2, 2, 1]), (1, [1, 2, 2]), (2, []), (3, [5])])).toOption == some true
#guard (prog.od.map (·.toList.isPerm [(2, []), (3, [5])])).toOption == some true
#guard (prog.st.map (·.toList.isPerm [(0, [1, 2, 3]), (1, [1, 2, 2]), (2, []), (3, [5])])).toOption == some true
#guard (prog.py.map (·.toList.isPerm [(0, [0, 1, 0]), (0, [0, 0, 1]), (0, [1, 0, 0]), (1, [])])).toOption == some true
#guard (prog.pz.map (·.toList.isPerm [(0, [[1, 2], [3], []]), (0, [[1, 2], [], [3]]), (0, [[3], [1, 2], []]),
  (0, [[3], [], [1, 2]]), (0, [[], [1, 2], [3]]), (0, [[], [3], [1, 2]]), (1, [[], []])])).toOption == some true
#guard (prog.m1.map (·.toList.isPerm [((), [1, 2, 3, 3, 4, 5, 6])])).toOption == some true
#guard (prog.m2.map (·.toList.isPerm [((), [1, 2, 3, 3, 4, 5, 6])])).toOption == some true
#guard (prog.m3.map (·.toList.isPerm [((), [1, 3, 5])])).toOption == some true
#guard (prog.cp.map (·.toList.isPerm [((1, 2), (1, 2)), ((3, 3), (3, 3))])).toOption == some true

end Rel.Lang.Test.preludeRows
