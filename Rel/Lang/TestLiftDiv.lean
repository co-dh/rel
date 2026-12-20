module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! The divisions lifted (§e): `rd (R S : N ⟶ N)` given the families `Rk Sk : K ⟶ N×N` is `rd⟪Rk, Sk⟫`, which
    is `fam fun i => rd (fib Rk i) (fib Sk i)`: the body runs at each key. Each lifted division against the rows worked
    by hand from its definition, against the same division of the fibres `R₀ S₀` (key 0) and `R₁ S₁` (key 1)
    unlifted. -/

rel_module

namespace Rel.Lang.TestLiftDiv
open Rel Rel.Prog Rel.Prelude

abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 1
def R₀ : N ⟶ N := {(0, 0), (0, 1), (1, 0)}
def S₀ : N ⟶ N := {(0, 0), (1, 1)}
def R₁ : N ⟶ N := {(1, 1)}
def S₁ : N ⟶ N := {(0, 1)}
def rd₀ : N ⟶ N := N.U ≫ (R₀ / S₀) ≫ N.U
def rd₁ : N ⟶ N := N.U ≫ (R₁ / S₁) ≫ N.U
def ld₀ : N ⟶ N := N.U ≫ (R₀ \ S₀) ≫ N.U
def ld₁ : N ⟶ N := N.U ≫ (R₁ \ S₁) ≫ N.U
def sd₀ : N ⟶ N := N.U ≫ symDiv R₀ S₀ ≫ N.U
def sd₁ : N ⟶ N := N.U ≫ symDiv R₁ S₁ ≫ N.U
-- the lifted rows, at `K = 0…1`: the families whose fibres are `R₀ S₀` at key 0 and `R₁ S₁` at key 1
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 1
def Rk : K ⟶ N × N := {(0, (0, 0)), (0, (0, 1)), (0, (1, 0)), (1, (1, 1))}
def Sk : K ⟶ N × N := {(0, (0, 0)), (0, (1, 1)), (1, (0, 1))}
def rd (R S : N ⟶ N) : N ⟶ N := N.U ≫ (R / S) ≫ N.U
def ld (R S : N ⟶ N) : N ⟶ N := N.U ≫ (R \ S) ≫ N.U
def sd (R S : N ⟶ N) : N ⟶ N := N.U ≫ symDiv R S ≫ N.U
def rdK : K ⟶ N × N := rd⟪Rk, Sk⟫
def ldK : K ⟶ N × N := ld⟪Rk, Sk⟫
def sdK : K ⟶ N × N := sd⟪Rk, Sk⟫
-- any body at the key, and a call given a family and a closed relation (`S₀` at every key)
def rdBody : K ⟶ N × N := fam fun k => N.U ≫ (fib Rk k / fib Sk k) ≫ N.U
def rdMix : K ⟶ N × N := fam fun k => rd (fib Rk k) S₀
def rdMix₁ : N ⟶ N := N.U ≫ (R₁ / S₀) ≫ N.U

/--
error: rel_program Rel.Lang.TestLiftDiv.prog: rdK: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
ldK: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
sdK: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
rdBody: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
rdMix: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: ⊤ ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
---
error: `Rel.Lang.TestLiftDiv.prog`: its statement uses [Rel.Lang.Program], which are not Rel vocabulary: a Rel term is built from Rel constants, Core class-level definitions, `≫ ° ⊓ ⊔ ≤ ⊥ ⊤ - / \ ᶜ 𝟙` and the connectives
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

-- the lifted rows, worked by hand: at key 0 the rows of `rd₀ ld₀ sd₀`, at key 1 those of `rd₁ ld₁ sd₁`
#guard (prog.rdK.map (·.toList.isPerm [(0, (0, 0)), (0, (0, 1)), (0, (1, 0)), (1, (0, 1)), (1, (1, 0)), (1, (1, 1))])).toOption
  == some true
#guard (prog.ldK.map (·.toList.isPerm [(0, (1, 0)), (1, (0, 0)), (1, (0, 1))])).toOption == some true
#guard (prog.sdK.map (·.toList.isPerm [(0, (1, 0)), (1, (0, 1)), (1, (1, 0))])).toOption == some true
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
