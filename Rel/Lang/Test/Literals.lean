module   public import Rel.Programs.Prelude.Lean public meta import Rel.Programs.Prelude.Lean public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

rel_module

/-! Literals (§c) and signed numbers (§a): a nested literal, each leaf position its own object; a generic definition
    at two objects; `nil` at its declared type; array literals against the arrays `cons` builds; a range `-3…3`,
    signed words, `succ ≤ <` and the value verbs on it, each against Lean's `Int` (`div` floors and `mod` takes the
    divisor's sign, as q's: `Int.fdiv`, `Int.fmod`). `X = {A,B}`, `K = {a,b}` as the codes `0 1`. Each old `test` and
    `print` is a definition and a `#guard`; the text front end's errors, printer, reader and the objects it infers
    for a literal have no form here, where a literal is a Lean term typed by its ascription. -/

namespace Rel.Lang.Test.literals
open Rel Rel.Prog Rel.Prelude

abbrev X : Obj := Obj.long
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 1
-- a nested literal: each leaf position its own object, the side their product
def Ls : X × N ⟶ N × X := {((0, 0), (1, 1)), ((1, 1), (0, 0))}
-- one generic definition at two objects: its variables instantiated at each use
def sw {C D : Obj} : C × D ⟶ D × C := ⟨π₂, π₁⟩
def g1 : X × N ⟶ N × X := ({((0, 0), (0, 0))} : X × N ⟶ X × N) ≫ sw
def g2 : N × X ⟶ X × N := ({((1, 1), (1, 1))} : N × X ⟶ N × X) ≫ sw
-- the declared type determines the object `nil` leaves open
def e0 : Obj.one ⟶ N.L := nil
-- a `where` item is a definition of its own
def a : N × N ⟶ N := π₂
def f : N × N ⟶ N := ({((0, 1), (0, 1))} : N × N ⟶ N × N) ≫ a

-- array literals: two or more items, or `[…]`, against `cons`
abbrev M : Obj := Obj.long
def x : Obj.one ⟶ M.L := {((), [3, 1, 2])}
def xc : Obj.one ⟶ M.L := ⟨({((), 3)} : Obj.one ⟶ M), ⟨({((), 1)} : Obj.one ⟶ M), ⟨({((), 2)} : Obj.one ⟶ M), nil⟩ ≫ cons⟩ ≫ cons⟩ ≫ cons
def one1 : Obj.one ⟶ M.L := {((), [1])}
def one1c : Obj.one ⟶ M.L := ⟨({((), 1)} : Obj.one ⟶ M), nil⟩ ≫ cons
def nest : Obj.one ⟶ M.L.L := {((), [[1], [2, 3]])}
def nestc : Obj.one ⟶ M.L.L := ⟨({((), [1])} : Obj.one ⟶ M.L), ⟨({((), [2, 3])} : Obj.one ⟶ M.L), nil⟩ ≫ cons⟩ ≫ cons
def prs : Obj.one ⟶ (M × M).L := {((), [(1, 2), (3, 4)])}
def prsc : Obj.one ⟶ (M × M).L := ⟨({((), (1, 2))} : Obj.one ⟶ M × M), ⟨({((), (3, 4))} : Obj.one ⟶ M × M), nil⟩ ≫ cons⟩ ≫ cons
-- an empty array as a key: the row `([], 3)` of a table at `M.L ⟶ M`
def cE : Obj.one ⟶ M := ({((), [])} : Obj.one ⟶ M.L) ≫ ({([], 3), ([1], 4)} : M.L ⟶ M)

-- signed numbers: `Z = -3…3`; each verb on every pair of `Z`, a row exactly where the result is in `Z` and the
-- divisor is not `0`
abbrev Z : Obj := Obj.long
def Z.U : Z ⟶ Z := range (-3) 3
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
def sx : K ⟶ Z := {(0, -1), (1, 2), (0, -3)}
def lx : K ⟶ Z.L := Λ sx ≫ elems
def dx : K ⟶ Z := sx - {(0, -3)}
def dl : Z ⟶ Z := ({(-1, -1)} : Z ⟶ Z) - {(2, 2)}
def s : Z ⟶ Z := succ Z.U
def le : Z ⟶ Z := leq Z.U
def lt : Z ⟶ Z := «<» Z.U
def W : Z × Z ⟶ Z × Z := Z.U × Z.U
def pl : Z × Z ⟶ Z := W ≫ plus ≫ Z.U
def tm : Z × Z ⟶ Z := W ≫ Row.times ≫ Z.U
def mi : Z × Z ⟶ Z := W ≫ minus ≫ Z.U
def dv : Z × Z ⟶ Z := W ≫ Row.div ≫ Z.U
def md : Z × Z ⟶ Z := W ≫ Row.mod ≫ Z.U
def mx : Z × Z ⟶ Z := W ≫ Row.max ≫ Z.U
def mn : Z × Z ⟶ Z := W ≫ Row.min ≫ Z.U
-- `-5…-1` is a range
abbrev Y : Obj := Obj.long
def Y.U : Y ⟶ Y := range (-5) (-1)
def ns : Y ⟶ Y := succ Y.U

/--
warning: #rel_compile: no `Rel.Lang.Test.literals.e0.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.a.den`: simp leaves the run term's side with [Relation.Comp, Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, OfNat.ofNat, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.f.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.xc.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.one1c.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.nestc.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.prsc.den`: simp leaves the run term's side with [Rel.Lang.nilDen]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.lx.den`: simp leaves the run term's side with [Relation.Comp, List, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.W.den`: simp leaves the run term's side with [Relation.Comp, Prod, Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, Rel.Obj.atom, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.pl.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.tm.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.mi.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.dv.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.md.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.mx.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.literals.mn.den`: simp leaves the run term's side with [Min.min, Rel, Pi.instMinForall_mathlib, Rel.Obj.El, Rel.Obj.prod, SemilatticeInf.toMin, Lattice.toSemilatticeInf, CompleteLattice.toLattice, Prop.instCompleteLattice, Eq, flip, Rel.Core.Rel.rpair, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Prop.instBooleanAlgebra, Rel.Core.Rel.graph, Prod.fst, Prod.snd]
-/
#guard_msgs in
#rel_compile prog

#guard (prog.Ls.map Tab.toList).toOption == some [((0, 0), (1, 1)), ((1, 1), (0, 0))]
#guard (prog.g1.map Tab.toList).toOption == some [((0, 0), (0, 0))]
#guard (prog.g2.map Tab.toList).toOption == some [((1, 1), (1, 1))]
#guard (prog.e0.map Tab.toList).toOption == some [((), [])]
#guard (prog.f.map Tab.toList).toOption == some [((0, 1), 1)]
#guard (prog.x.map Tab.toList).toOption == some [((), [3, 1, 2])]
#guard (do pure ((← prog.x.map Tab.toList) == (← prog.xc.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.one1.map Tab.toList) == (← prog.one1c.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.nest.map Tab.toList) == (← prog.nestc.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.prs.map Tab.toList) == (← prog.prsc.map Tab.toList))).toOption == some true
#guard (prog.cE.map Tab.toList).toOption == some [((), 3)]

#guard (prog.sx.map (·.toList.isPerm [(0, -3), (0, -1), (1, 2)])).toOption == some true
#guard (prog.dx.map (·.toList.isPerm [(0, -1), (1, 2)])).toOption == some true
#guard (prog.dl.map (·.toList.isPerm [(-1, -1)])).toOption == some true
#guard (prog.lx.map (·.toList.isPerm [(0, [-3, -1]), (1, [2])])).toOption == some true
-- `succ` at `-1` gives `0`, at the top `3` nothing; `≤`, `<` the numeric order
#guard let zs : List Int := (List.range 7).map fun k : Nat => (k : Int) - 3
  let ints (R : Tab .long .long) : List (Int × Int) := R.toList.map fun (a, b) => (a.toInt, b.toInt)
  (prog.s.map fun R => (ints R).isPerm ((zs.filter (· < 3)).map fun a => (a, a + 1))).toOption == some true
#guard let zs : List Int := (List.range 7).map fun k : Nat => (k : Int) - 3
  let ints (R : Tab .long .long) : List (Int × Int) := R.toList.map fun (a, b) => (a.toInt, b.toInt)
  [(prog.le, fun (a b : Int) => decide (a ≤ b)), (prog.lt, fun a b => decide (a < b))].all fun (R, f) =>
  match R.toOption with
  | some R => (ints R).isPerm ((zs.flatMap fun a => zs.map (a, ·)).filter fun (a, b) => f a b)
  | none => false
#guard let zs : List Int := (List.range 7).map fun k : Nat => (k : Int) - 3
  let ints (R : Tab .long .long) : List (Int × Int) := R.toList.map fun (a, b) => (a.toInt, b.toInt)
  [(prog.pl, fun (a b : Int) => some (a + b)), (prog.tm, fun a b => some (a * b)), (prog.mi, fun a b => some (a - b)),
    (prog.dv, fun a b => if b == 0 then none else some (a.fdiv b)),
    (prog.md, fun a b => if b == 0 then none else some (a.fmod b)),
    (prog.mx, fun a b => some (max a b)), (prog.mn, fun a b => some (min a b))].all fun (R, f) =>
  match R.toOption with
  | some R => (R.toList.map fun ((a, b), c) => ((a.toInt, b.toInt), c.toInt)).isPerm
      ((zs.flatMap fun a => zs.map (a, ·)).filterMap fun (a, b) =>
        (f a b).bind fun c => if zs.contains c then some ((a, b), c) else none)
  | none => false
#guard let zs : List Int := (List.range 7).map fun k : Nat => (k : Int) - 3
  let ints (R : Tab .long .long) : List (Int × Int) := R.toList.map fun (a, b) => (a.toInt, b.toInt)
  (prog.ns.map fun R => (ints R).isPerm [(-5, -4), (-4, -3), (-3, -2), (-2, -1)]).toOption == some true

end Rel.Lang.Test.literals
