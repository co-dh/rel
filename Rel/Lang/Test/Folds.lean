module public import Rel.Programs.Prelude.Lean.Compile public meta import Rel.Programs.Prelude.Lean.Compile @[expose] public section

rel_module

/-! The order of `est`, `front`, `thinL` given as a converse `Q°` against the converse written out: a builtin
    (`(leq U)°`: the old `est(≤°) = est(≥)` rows compared two spellings of one Lean term and are gone), a parametrised definition applied then conversed (`R rating°`), and a
    monomorphic one (`R₀°`). `E = {a,b,c}` as the codes `0 1 2`. Each old `test e₁ = e₂` is a `#guard` comparing
    both sides as sets, each `print` a `#guard` on its rows worked by hand. -/

namespace Rel.Lang.Test.estConv
open Rel Rel.Prog Rel.Prelude

abbrev E : Obj := Obj.long
def E.U : E ⟶ E := range 0 2
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 20
def rating : E ⟶ N := {(0, 3), (1, 7), (2, 2)}
def H : E ⟶ E.L := {(0, [0, 1]), (0, [1, 2]), (0, [0, 2]), (1, [1, 2]), (1, [0, 1])}
def Hn : N ⟶ N := {(1, 3), (1, 5), (2, 4), (2, 9)}
def cost (r : A ⟶ N) : A.L ⟶ N := L r ≫ sum
def R (r : A ⟶ N) : A.L ⟶ A.L := cost r ≫ leq N.U ≫ (cost r)°
def Rc (r : A ⟶ N) : A.L ⟶ A.L := cost r ≫ (leq N.U)° ≫ (cost r)°
def R₀ : E.L ⟶ E.L := cost rating ≫ leq N.U ≫ (cost rating)°
def R₀c : E.L ⟶ E.L := cost rating ≫ (leq N.U)° ≫ (cost rating)°
def nEst : N ⟶ N := N.U ≫ Λ Hn ≫ est ((leq N.U)°)
def hEstR : E ⟶ E.L := E.U ≫ Λ H ≫ est ((R rating)°)
def hEstRc : E ⟶ E.L := E.U ≫ Λ H ≫ est (Rc rating)
def hFrontR : E ⟶ E.L.L := E.U ≫ Λ H ≫ elems ≫ front ((R rating)°)
def hFrontRc : E ⟶ E.L.L := E.U ≫ Λ H ≫ elems ≫ front (Rc rating)
def hEst₀ : E ⟶ E.L := E.U ≫ Λ H ≫ est (R₀°)
def hEst₀c : E ⟶ E.L := E.U ≫ Λ H ≫ est R₀c
def hFront₀ : E ⟶ E.L.L := E.U ≫ Λ H ≫ elems ≫ front (R₀°)
def hFront₀c : E ⟶ E.L.L := E.U ≫ Λ H ≫ elems ≫ front R₀c
def hThin₀ : E ⟶ E.L.L := E.U ≫ Λ H ≫ elems ≫ thinL (R₀°)
def hThin₀c : E ⟶ E.L.L := E.U ≫ Λ H ≫ elems ≫ thinL R₀c
def hEstLe₀ : E ⟶ E.L := E.U ≫ Λ H ≫ est R₀
def hEstLe : E ⟶ E.L := E.U ≫ Λ H ≫ est (R rating)

/--
warning: #rel_compile: no `Rel.Lang.Test.estConv.cost.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, Int.le, Int, instOfNat, Int64.toInt, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.R.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.Rc.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.R₀.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.R₀c.den`: simp leaves the run term's side with [Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.nEst.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hEstR.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hEstRc.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hFrontR.den`: simp leaves the run term's side with [Rel.Lang.frontDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hFrontRc.den`: simp leaves the run term's side with [Rel.Lang.frontDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hEst₀.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hEst₀c.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hFront₀.den`: simp leaves the run term's side with [Rel.Lang.frontDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hFront₀c.den`: simp leaves the run term's side with [Rel.Lang.frontDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hThin₀.den`: simp leaves the run term's side with [Rel.Rep.thinLDen, Decidable.decide, Rel.Lang.sumAt, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hThin₀c.den`: simp leaves the run term's side with [Rel.Rep.thinLDen, Decidable.decide, Rel.Lang.sumAt, Classical.propDecidable, Eq.rec, Rel.Obj, And.left, And.intro, id, Eq.refl]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hEstLe₀.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
---
warning: #rel_compile: no `Rel.Lang.Test.estConv.hEstLe.den`: simp leaves the run term's side with [Rel.Lang.estDen, Prod, Rel.Obj.prod, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.sumAt]
-/
#guard_msgs in
#rel_compile prog

#guard (do pure ((← prog.hEstR.map Tab.toList).isPerm (← prog.hEstRc.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.hFrontR.map Tab.toList).isPerm (← prog.hFrontRc.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.hEst₀.map Tab.toList).isPerm (← prog.hEst₀c.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.hFront₀.map Tab.toList).isPerm (← prog.hFront₀c.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.hThin₀.map Tab.toList).isPerm (← prog.hThin₀c.map Tab.toList))).toOption == some true
#guard (do pure ((← prog.hEstLe₀.map Tab.toList).isPerm (← prog.hEstLe.map Tab.toList))).toOption == some true
-- by hand: `R°` picks the greatest cost (`a b`, 10), `R` the least (`a c`, 5; at `b`: `b c`, 9)
#guard (prog.nEst.map (·.toList.isPerm [(1, 5), (2, 9)])).toOption == some true
#guard (prog.hEstR.map (·.toList.isPerm [(0, [0, 1]), (1, [0, 1])])).toOption == some true
#guard (prog.hEstLe.map (·.toList.isPerm [(0, [0, 2]), (1, [1, 2])])).toOption == some true

end Rel.Lang.Test.estConv
