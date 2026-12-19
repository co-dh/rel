module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The divisions lifted (§e): `rd (R S : N ⟶ N)` given the families `Rk Sk : K ⟶ N×N` is `rd⟪Rk, Sk⟫`, which
    is `fam fun i => rd (fib Rk i) (fib Sk i)`: the body runs at each key. Each lifted division against the rows worked
    by hand from its definition, against the same division of the fibres `R₀ S₀` (key 0) and `R₁ S₁` (key 1)
    unlifted, and against its definition by the rows `∼ ∘ °`. -/

rel_module

namespace Rel.Lang.TestLiftDiv
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 1
def R₀ : N ⟶ N := {(0, 0), (0, 1), (1, 0)}
def S₀ : N ⟶ N := {(0, 0), (1, 1)}
def R₁ : N ⟶ N := {(1, 1)}
def S₁ : N ⟶ N := {(0, 1)}
def rd₀ : N ⟶ N := R₀ / S₀
def rd₁ : N ⟶ N := R₁ / S₁
def ld₀ : N ⟶ N := R₀ \ S₀
def ld₁ : N ⟶ N := R₁ \ S₁
def sd₀ : N ⟶ N := symDiv R₀ S₀
def sd₁ : N ⟶ N := symDiv R₁ S₁
-- the definitions by the rows `∼ ∘ °`: `R/S = ∼((∼R)S°)`, `R\S = ∼(R°(∼S))`, `R ÷ S = R/S ∩ (S/R)°`
def rdRows₀ : N ⟶ N := (R₀ᶜ ≫ S₀°)ᶜ
def rdRows₁ : N ⟶ N := (R₁ᶜ ≫ S₁°)ᶜ
def ldRows₀ : N ⟶ N := (R₀° ≫ S₀ᶜ)ᶜ
def ldRows₁ : N ⟶ N := (R₁° ≫ S₁ᶜ)ᶜ
def sdRows₀ : N ⟶ N := (R₀ᶜ ≫ S₀°)ᶜ ⊓ ((S₀ᶜ ≫ R₀°)ᶜ)°
def sdRows₁ : N ⟶ N := (R₁ᶜ ≫ S₁°)ᶜ ⊓ ((S₁ᶜ ≫ R₁°)ᶜ)°
-- the lifted rows, at `K = 0…1`: the families whose fibres are `R₀ S₀` at key 0 and `R₁ S₁` at key 1
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
def Rk : K ⟶ N × N := {(0, (0, 0)), (0, (0, 1)), (0, (1, 0)), (1, (1, 1))}
def Sk : K ⟶ N × N := {(0, (0, 0)), (0, (1, 1)), (1, (0, 1))}
def rd (R S : N ⟶ N) : N ⟶ N := R / S
def ld (R S : N ⟶ N) : N ⟶ N := R \ S
def sd (R S : N ⟶ N) : N ⟶ N := symDiv R S
def rdRows (R S : N ⟶ N) : N ⟶ N := (Rᶜ ≫ S°)ᶜ
def ldRows (R S : N ⟶ N) : N ⟶ N := (R° ≫ Sᶜ)ᶜ
def sdRows (R S : N ⟶ N) : N ⟶ N := (Rᶜ ≫ S°)ᶜ ⊓ ((Sᶜ ≫ R°)ᶜ)°
def rdK : K ⟶ N × N := rd⟪Rk, Sk⟫
def ldK : K ⟶ N × N := ld⟪Rk, Sk⟫
def sdK : K ⟶ N × N := sd⟪Rk, Sk⟫
def rdRowsK : K ⟶ N × N := rdRows⟪Rk, Sk⟫
def ldRowsK : K ⟶ N × N := ldRows⟪Rk, Sk⟫
def sdRowsK : K ⟶ N × N := sdRows⟪Rk, Sk⟫
-- any body at the key, and a call given a family and a closed relation (`S₀` at every key)
def rdBody : K ⟶ N × N := fam fun k => fib Rk k / fib Sk k
def rdMix : K ⟶ N × N := fam fun k => rd (fib Rk k) S₀
def rdMix₁ : N ⟶ N := R₁ / S₀

/--
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rd₀.den`: simp leaves the run term's side with [flip, Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rd₁.den`: simp leaves the run term's side with [flip, Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ld₀.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Obj.atom, Rel, Rel.Obj.El, Rel.Lang.TestLiftDiv.N, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ld₁.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sd₀.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sd₁.den`: simp leaves the run term's side with [Rel.Obj.atom, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdRows₀.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdRows₁.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ldRows₀.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ldRows₁.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, Rel.Obj.atom, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sdRows₀.den`: simp leaves the run term's side with [Rel.Obj.atom, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sdRows₁.den`: simp leaves the run term's side with [Rel.Obj.atom, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rd.den`: simp leaves the run term's side with [flip, Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ld.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sd.den`: simp leaves the run term's side with [Rel.Lang.ldivDen, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdRows.den`: simp leaves the run term's side with [SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ldRows.den`: simp leaves the run term's side with [SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sdRows.den`: simp leaves the run term's side with [SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdK.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ldK.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sdK.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Eq, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdRowsK.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.ldRowsK.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.sdRowsK.den`: simp leaves the run term's side with [Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Eq, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdBody.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdMix.den`: simp leaves the run term's side with [Relation.Comp, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Prop.instBooleanAlgebra, Top.top, Pi.instTopForall, BooleanAlgebra.toTop, Min.min, Pi.instMinForall_mathlib, SemilatticeInf.toMin, Lattice.toSemilatticeInf, Eq, flip, Rel.Core.Rel.rpair, Rel.Core.Rel.graph, Prod.snd, Prod.fst, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.TestLiftDiv.rdMix₁.den`: simp leaves the run term's side with [flip, Rel.Lang.ldivDen, Rel.Obj.atom, Rel.Core.Rel.corefl, And, LE.le, Int, Int.instLEInt, instOfNat, Int64.toInt]
-/
#guard_msgs in
#rel_compile prog

-- compared as sets: `Tab.toList` order is the table's
#guard (prog.rd₀.map (·.toList.isPerm [(0, 0), (0, 1), (1, 0)])).toOption == some true
#guard (prog.rd₁.map (·.toList.isPerm [(0, 1), (1, 0), (1, 1)])).toOption == some true
#guard (prog.ld₀.map (·.toList.isPerm [(1, 0)])).toOption == some true
#guard (prog.ld₁.map (·.toList.isPerm [(0, 0), (0, 1)])).toOption == some true
#guard (prog.sd₀.map (·.toList.isPerm [(1, 0)])).toOption == some true
#guard (prog.sd₁.map (·.toList.isPerm [(0, 1), (1, 0)])).toOption == some true
-- each division against its definition by the rows, by value as a set
#guard [(prog.rd₀, prog.rdRows₀), (prog.rd₁, prog.rdRows₁), (prog.ld₀, prog.ldRows₀), (prog.ld₁, prog.ldRows₁),
    (prog.sd₀, prog.sdRows₀), (prog.sd₁, prog.sdRows₁)].all fun (d, e) =>
  (do pure ((← d.map Tab.toList).isPerm (← e.map Tab.toList))).toOption == some true

-- the lifted rows, worked by hand: at key 0 the rows of `rd₀ ld₀ sd₀`, at key 1 those of `rd₁ ld₁ sd₁`
#guard (prog.rdK.map (·.toList.isPerm [(0, (0, 0)), (0, (0, 1)), (0, (1, 0)), (1, (0, 1)), (1, (1, 0)), (1, (1, 1))])).toOption
  == some true
#guard (prog.ldK.map (·.toList.isPerm [(0, (1, 0)), (1, (0, 0)), (1, (0, 1))])).toOption == some true
#guard (prog.sdK.map (·.toList.isPerm [(0, (1, 0)), (1, (0, 1)), (1, (1, 0))])).toOption == some true
-- each lifted division against its definition by the rows, lifted
#guard [(prog.rdK, prog.rdRowsK), (prog.ldK, prog.ldRowsK), (prog.sdK, prog.sdRowsK)].all fun (d, e) =>
  (do pure ((← d.map Tab.toList).isPerm (← e.map Tab.toList))).toOption == some true
-- the fibre at each key is the division of the fibres, unlifted
#guard [(prog.rdK, prog.rd₀, prog.rd₁), (prog.ldK, prog.ld₀, prog.ld₁), (prog.sdK, prog.sd₀, prog.sd₁)].all fun (d, d₀, d₁) =>
  (do
    let f : List (Int64 × Int64 × Int64) ← d.map Tab.toList
    let fb (k : Int64) := f.filterMap fun (p : Int64 × Int64 × Int64) => if p.1 == k then some p.2 else none
    pure ((fb 0).isPerm (← d₀.map Tab.toList) && (fb 1).isPerm (← d₁.map Tab.toList))).toOption == some true
-- the body written out is the lifted call; the mixed call's fibres are `rd₀` and `R₁ / S₀`
#guard (do pure ((← prog.rdBody.map Tab.toList).isPerm (← prog.rdK.map Tab.toList))).toOption == some true
#guard (do
    let f : List (Int64 × Int64 × Int64) ← prog.rdMix.map Tab.toList
    let fb (k : Int64) := f.filterMap fun (p : Int64 × Int64 × Int64) => if p.1 == k then some p.2 else none
    pure ((fb 0).isPerm (← prog.rd₀.map Tab.toList) && (fb 1).isPerm (← prog.rdMix₁.map Tab.toList))).toOption == some true
-- by hand, at key 0: `R₀ 0 = {0,1}`, `R₀ 1 = {0}`, `S₀ 0 = {0}`, `S₀ 1 = {1}`; `a (R/S) c ⟺ S c ⊆ R a`, so `c = 0`
-- takes `a ∈ {0,1}` and `c = 1` takes `a = 0`. At key 1: `R₁ 1 = {1}`, `S₁ 0 = {1}`, `S₁ 1 = ∅`, so `c = 0` takes
-- `a = 1` and `c = 1` every `a`. `b (R\S) c ⟺ R°b ⊆ S°c`; `÷` pairs the equal images (`(R₀,S₀)`: `1 ↦ 0`).

end Rel.Lang.TestLiftDiv
