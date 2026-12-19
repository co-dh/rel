module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile @[expose] public section

/-! The kernel path, steps T4, T5, T7: `kernT45` uses `≤ < succ plus Λ E nil at` and the rows
    `∋ τ length setify sum snoc cons cat zip cons° snoc° cat°`, on inputs with empty cells and duplicate rows.
    `es`, `th` are `est(≤)`, `front(≤)` on `x` (`est` reads a set: `x ≫ setify`). A set-valued row is
    compared through `elems`, its elements in ascending order. Each old `test e = literal` is a `#guard` on `e`'s
    rows worked by hand, compared as a set; the `test`s of the literal inputs against themselves are gone.
    Not ported: `lenFoldP` (the old elaborator's refusal of the fold base `0` outside `P = 1…5`, a `rel_program`
    front-end message, gone with that front end) and the two "not vacuous" checks on the old expansion (every row below is compared by value). -/

rel_module

namespace Rel.Lang.Test.kernT45
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 5
def r : N ⟶ N := {(1, 2), (2, 3), (3, 3)}
def w : N ⟶ N × N := {(1, (1, 2)), (2, (3, 4)), (3, (5, 5))}
def un : N ⟶ N := N.U
def x : N ⟶ N.L := {(1, [3, 1, 2]), (2, []), (3, [1, 2]), (4, [1, 2])}
def pa : N ⟶ N.L × N := {(1, ([3, 1], 2)), (2, ([], 4)), (3, ([3, 1], 2))}
def pc : N ⟶ N × N.L := {(1, (2, [3, 1])), (2, (4, []))}
def pp : N ⟶ N.L × N.L := {(1, ([3, 1], [2, 2])), (2, ([], [4])), (3, ([], []))}
def rle : N ⟶ N := r ≫ leq N.U
def lq : N ⟶ N := leq N.U ≫ r
def rlt : N ⟶ N := r ≫ «<» N.U
def sc : N ⟶ N := r ≫ succ N.U
def pl : N ⟶ N := w ≫ plus ≫ N.U
def lr : N ⟶ N.L := Λ r ≫ elems
def lw : N ⟶ (N × N).L := Λ w ≫ elems
def er : N ⟶ N.L := x ≫ setify ≫ E r ≫ elems
def ew : N ⟶ (N × N).L := x ≫ setify ≫ E w ≫ elems
def nl : N ⟶ N.L := r ≫ nil
def a1 : N ⟶ N := x ≫ «at» 1
def ms : N ⟶ N := x ≫ ∋
def tu : N ⟶ N.L := r ≫ τ ≫ elems
def ln : N ⟶ N := x ≫ length N.U
def st : N ⟶ N.L := x ≫ setify ≫ elems
def sm : N ⟶ N := x ≫ sum ≫ N.U
def sn : N ⟶ N.L := pa ≫ snoc
def cn : N ⟶ N.L := pc ≫ cons
def ct : N ⟶ N.L := pp ≫ cat
def zp : N ⟶ (N × N).L := pp ≫ zip
def zm : N ⟶ N × N := zp ≫ ∋
def uc : N ⟶ N × N.L := x ≫ cons°
def us : N ⟶ N.L × N := x ≫ snoc°
def ut : N ⟶ N.L × N.L := x ≫ cat°
def es : N ⟶ N := x ≫ setify ≫ est (leq N.U)
def th : N ⟶ N.L := x ≫ front (leq N.U)

/-- `sum = ⦇0, plus⦈` at an object with a universe runs as its fold with every step, not only the result, kept in the
    object (`plus ≫ M.U`): `3 3 -3` has the partial sum `3+3 = 6 ∉ M`. `g` the same inside a definition generic over
    its source. -/
abbrev M : Obj := Obj.long
def M.U : M ⟶ M := range (-3) 3
def zr : Obj.one ⟶ M := {((), 0)}
def a : M ⟶ M.L := {(1, [3, 3, -3]), (2, [3, -3, 3]), (3, [])}
def s : M ⟶ M := a ≫ ⦇zr, plus ≫ M.U⦈
def g (R : A ⟶ M.L) : A ⟶ M := R ≫ ⦇zr, plus ≫ M.U⦈
def t : M ⟶ M := g a

/-- `front` reads its test on the diagonal (`frontDen`: `TQ (b,c) (b,c)`), so a `Q` that is not coreflexive counts
    only at its diagonal. `qn` has `(2,1) ↦ (2,1)` and `(1,2) ↦ (2,1)`: on the diagonal `2` beats `1` strictly. -/
def qn : N × N ⟶ N × N := {((1, 2), (2, 1)), ((2, 1), (2, 1))}
def pd : N ⟶ N.L × N.L := {(1, ([1], [2])), (2, ([2], [1])), (3, ([], [1]))}

/--
warning: #rel_compile: no `Rel.Lang.Test.kernT45.pl.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.lr.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.lw.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.nl.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.a1.den`: simp leaves the run term's side with [Prod, Rel.Core.Rel.rpair, Eq, Top.top, Pi.instTopForall, Rel.Obj.arr, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Lang.atOn]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.tu.den`: simp leaves the run term's side with [Rel.Core.Rel.graph, List.cons, List.nil]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.ln.den`: simp leaves the run term's side with [Function.comp, Nat, GT.gt, instLTNat, List.length, Int64.ofNat]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.sm.den`: simp leaves the run term's side with [Rel.Core.MonoRelator.map, Rel.Core.Relator.toMonoRelator, Rel.Core.listRelator, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.sn.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.ct.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.us.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.ut.den`: simp leaves the run term's side with [HAppend.hAppend, instHAppendOfAppend, List.instAppend]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.es.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.th.den`: simp leaves the run term's side with [Rel.Lang.frontDen, Min.min, Prod, Pi.instMinForall_mathlib, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.s.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.g.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.kernT45.t.den`: simp leaves the run term's side with [Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
-/
#guard_msgs in
#rel_compile prog

-- the rows worked by hand from each definition's relations, not read from a run
#guard (prog.un.map (·.toList.isPerm [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)])).toOption == some true
#guard (prog.rle.map (·.toList.isPerm [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5)])).toOption == some true
#guard (prog.lq.map (·.toList.isPerm [(0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (3, 3)])).toOption == some true
#guard (prog.rlt.map (·.toList.isPerm [(1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)])).toOption == some true
#guard (prog.sc.map (·.toList.isPerm [(1, 3), (2, 4), (3, 4)])).toOption == some true
-- `2+3+4 = 7` and `5+5` are not in `N = 0…5`
#guard (prog.pl.map (·.toList.isPerm [(1, 3)])).toOption == some true
-- `Λ` on all of `N`: an element `r` relates to nothing has the empty set
#guard (prog.lr.map (·.toList.isPerm [(0, []), (1, [2]), (2, [3]), (3, [3]), (4, []), (5, [])])).toOption == some true
#guard (prog.lw.map (·.toList.isPerm [(0, []), (1, [(1, 2)]), (2, [(3, 4)]), (3, [(5, 5)]), (4, []), (5, [])])).toOption == some true
-- `E(r)`: the cell read as a set, its image under `r`
#guard (prog.er.map (·.toList.isPerm [(1, [2, 3]), (2, []), (3, [2, 3]), (4, [2, 3])])).toOption == some true
#guard (prog.ew.map (·.toList.isPerm [(1, [(1, 2), (3, 4), (5, 5)]), (2, []), (3, [(1, 2), (3, 4)]), (4, [(1, 2), (3, 4)])])).toOption == some true
#guard (prog.nl.map (·.toList.isPerm [(1, []), (2, []), (3, [])])).toOption == some true
#guard (prog.a1.map (·.toList.isPerm [(1, 1), (3, 2), (4, 2)])).toOption == some true
#guard (prog.ms.map (·.toList.isPerm [(1, 1), (1, 2), (1, 3), (3, 1), (3, 2), (4, 1), (4, 2)])).toOption == some true
#guard (prog.tu.map (·.toList.isPerm [(1, [2]), (2, [3]), (3, [3])])).toOption == some true
#guard (prog.ln.map (·.toList.isPerm [(1, 3), (2, 0), (3, 2), (4, 2)])).toOption == some true
#guard (prog.st.map (·.toList.isPerm [(1, [1, 2, 3]), (2, []), (3, [1, 2]), (4, [1, 2])])).toOption == some true
-- `3+1+2 = 6` is not in `N = 0…5`, as `pl` drops `7`
#guard (prog.sm.map (·.toList.isPerm [(2, 0), (3, 3), (4, 3)])).toOption == some true
#guard (prog.sn.map (·.toList.isPerm [(1, [3, 1, 2]), (2, [4]), (3, [3, 1, 2])])).toOption == some true
#guard (prog.cn.map (·.toList.isPerm [(1, [2, 3, 1]), (2, [4])])).toOption == some true
#guard (prog.ct.map (·.toList.isPerm [(1, [3, 1, 2, 2]), (2, [4]), (3, [])])).toOption == some true
-- `zip` stops at the shorter array
#guard (prog.zp.map (·.toList.isPerm [(1, [(3, 2), (1, 2)]), (2, []), (3, [])])).toOption == some true
#guard (prog.zm.map (·.toList.isPerm [(1, (3, 2)), (1, (1, 2))])).toOption == some true
#guard (prog.uc.map (·.toList.isPerm [(1, (3, [1, 2])), (3, (1, [2])), (4, (1, [2]))])).toOption == some true
#guard (prog.us.map (·.toList.isPerm [(1, ([3, 1], 2)), (3, ([1], 2)), (4, ([1], 2))])).toOption == some true
#guard (prog.ut.map (·.toList.isPerm [(1, ([], [3, 1, 2])), (1, ([3], [1, 2])), (1, ([3, 1], [2])), (1, ([3, 1, 2], [])),
  (2, ([], [])), (3, ([], [1, 2])), (3, ([1], [2])), (3, ([1, 2], [])), (4, ([], [1, 2])), (4, ([1], [2])),
  (4, ([1, 2], []))])).toOption == some true
-- `est(≤)`: the element `≤` every other one, the least; `front(≤)` the list of them
#guard (prog.es.map (·.toList.isPerm [(1, 1), (3, 1), (4, 1)])).toOption == some true
#guard (prog.th.map (·.toList.isPerm [(1, [1]), (2, []), (3, [1]), (4, [1])])).toOption == some true
-- from the start, `3 3 -3` gives 3, 6 (dropped); `3 -3 3` gives 3, 0, 3; `[]` gives 0
#guard (prog.s.map (·.toList.isPerm [(2, 3), (3, 0)])).toOption == some true
#guard (prog.t.map (·.toList.isPerm [(2, 3), (3, 0)])).toOption == some true

-- by hand on `x`: `3 1 2` keeps `2 3`, `1 2` keeps `2`, `[]` keeps `[]`. A reading by domain would keep `1 2 3`
-- and `1 2`; `Q(D) − dom(swap)` on pairs would keep `1 3` and `[1]`
#guard (do
    let X ← prog.x
    let Q ← prog.qn
    let l ← (Tab.front (fun _ => .ok Q) X.val).map Tab.toList
    pure (l.isPerm [([3, 1, 2], [2, 3]), ([], []), ([1, 2], [2])])).toOption == some true
/-! `thinL` and `merge` read `qn` on the diagonal too (`diag`): `a ≤ b` is `(a,b) qn (a,b)`, so only `2 ≤ 1`.
    `thinL`, right fold of `bump` from `[]`, by hand: `3 1 2`: `2` gives `[2]`; `1` meets `2`, `2 ≤ 1`, keeps `[2]`; `3`
    meets `2`, neither, gives `3 2`. `1 2` gives `[2]`, `[]` gives `[]`. `merge` on `pp`: `[1] [2]`, not `1 ≤ 2`, takes
    `2` first: `2 1`; `[2] [1]`, `2 ≤ 1`: `2 1`; `[] [1]`: `[1]`. -/
#guard (do
    let X ← prog.x
    let Q ← prog.qn
    let l ← (Tab.thinL (fun _ => .ok Q) X.val).map Tab.toList
    pure (l.isPerm [([3, 1, 2], [3, 2]), ([], []), ([1, 2], [2])])).toOption == some true
#guard (do
    let P ← prog.pd
    let Q ← prog.qn
    let l ← (Tab.merge (fun _ => .ok Q) P).map Tab.toList
    pure (l.isPerm [(1, [2, 1]), (2, [2, 1]), (3, [1])])).toOption == some true

end Rel.Lang.Test.kernT45
