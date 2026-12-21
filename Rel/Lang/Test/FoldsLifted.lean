module   public import Rel.Lang.Laws.Prog public meta import Rel.Lang.Laws.Prog public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

/-! Folds given a family (§e), from `Test/Folds`' `foldLaw` and `foldClosed`: `p⟪Fm⟫` is
    `fam fun k => p (fib Fm k)`, and at each key of the three-key family `Fm` the fibre of the lifted fold is the fold
    of the fibre, compared by value as a set; every fibre has rows. `X = {A,B,C}` as the codes `0 1 2`. -/

rel_module

namespace Rel.Lang.Test.foldsLifted
open Rel Rel.Prog Rel.Prelude

abbrev X : Obj := Obj.long
def X.U : X ⟶ X := range 0 2
abbrev K : Obj := Obj.long
def K.U : K ⟶ K := range 0 2
abbrev L : Obj := Obj.long
def L.U : L ⟶ L := range 5 6
def ℓ : Obj.one ⟶ L.L := {((), [5, 6])}
-- the seed: every pair `(a,a)` of `X`
def δ : Obj.one ⟶ X × X := ⊤ ≫ X.U ≫ ⟨𝟙, 𝟙⟩
def G : X ⟶ X := {(0, 1), (2, 2)}
-- `p(R)` holds the pairs `(a,b)` with `b` at most two steps of `R` from `a`: each of the two rounds keeps the pair
-- or steps its second by `R`
def p (R : X ⟶ X) : X × X ⟶ X × X := ran (ℓ ≫ ⦇δ, π₁ ⊔ π₁ ≫ (𝟙 × R)⦈)
-- a step with closed parts: `G`, `G / R` (a division, framed by its universes), `dom R`, `⟨π₁,π₁⟩`, each keyed on
-- the pairs a round meets
def q (R : X ⟶ X) : X × X ⟶ X × X :=
  ran (ℓ ≫ ⦇δ, π₁ ≫ (𝟙 × G) ⊔ π₁ ≫ (𝟙 × (X.U ≫ (G / R) ≫ X.U)) ⊔ π₁ ≫ (𝟙 × dom R) ⊔ π₁ ≫ ⟨π₁, π₁⟩⦈)
def R₀ : X ⟶ X := {(0, 1)}
def R₁ : X ⟶ X := {(0, 1), (1, 2)}
def R₂ : X ⟶ X := {(0, 1), (1, 2), (2, 0)}
def Fm : K ⟶ X × X := {(0, (0, 1)), (1, (0, 1)), (1, (1, 2)), (2, (0, 1)), (2, (1, 2)), (2, (2, 0))}
def pF : K ⟶ (X × X) × (X × X) := p⟪Fm⟫
def p₀ : X × X ⟶ X × X := p R₀
def p₁ : X × X ⟶ X × X := p R₁
def p₂ : X × X ⟶ X × X := p R₂
def qF : K ⟶ (X × X) × (X × X) := q⟪Fm⟫
def q₀ : X × X ⟶ X × X := q R₀
def q₁ : X × X ⟶ X × X := q R₁
def q₂ : X × X ⟶ X × X := q R₂

/--
error: #rel_compile: no `Rel.Lang.Test.foldsLifted.pF.den`: #rel_compile reify: `Rel.Lang.Test.foldsLifted.pF`: its body (Tm.prim
      ranRow).arg
  ((Tm.call [] `Rel.Lang.Test.foldsLifted.ℓ none [] prog.ℓ.s).comp
    (((Tm.prim ranRow).arg (Tm.call [] `Rel.Lang.Test.foldsLifted.δ none [] prog.δ.s)).fold
      (Tm.outl.join
        (Tm.outl.comp
          (Tm.id.prod (Tm.var 0)))))) has a node with no lift to a family (`Tm.lift`): fam fun i => p (fib Fm i)
---
error: #rel_compile: no `Rel.Lang.Test.foldsLifted.qF.den`: #rel_compile reify: `Rel.Lang.Test.foldsLifted.qF`: its body (Tm.prim
      ranRow).arg
  ((Tm.call [] `Rel.Lang.Test.foldsLifted.ℓ none [] prog.ℓ.s).comp
    (((Tm.prim ranRow).arg (Tm.call [] `Rel.Lang.Test.foldsLifted.δ none [] prog.δ.s)).fold
      ((((Tm.outl.comp (Tm.id.prod (Tm.call [] `Rel.Lang.Test.foldsLifted.G none [] prog.G.s))).join
                (Tm.outl.comp
                  (Tm.id.prod
                    ((Tm.call [] `Rel.Lang.Test.foldsLifted.X.U none [] prog.X.U.s).comp
                      (((Tm.call [] `Rel.Lang.Test.foldsLifted.G none [] prog.G.s).rdiv (Tm.var 0) Tm.id Tm.id).comp
                        (Tm.call [] `Rel.Lang.Test.foldsLifted.X.U none [] prog.X.U.s)))))).join
            (Tm.outl.comp (Tm.id.prod ((Tm.prim domRow).arg (Tm.var 0))))).join
        (Tm.outl.comp
          (Tm.outl.pair Tm.outl))))) has a node with no lift to a family (`Tm.lift`): fam fun i => q (fib Fm i)
-/
#guard_msgs in
#rel_compile prog

#guard (do
  let f : List (Int64 × (Int64 × Int64) × (Int64 × Int64)) ← prog.pF.map Tab.toList
  let P0 ← prog.p₀.map Tab.toList
  let P1 ← prog.p₁.map Tab.toList
  let P2 ← prog.p₂.map Tab.toList
  let fb (k : Int64) := f.filterMap fun (p : Int64 × (Int64 × Int64) × (Int64 × Int64)) => if p.1 == k then some p.2 else none
  pure (!P0.isEmpty && (fb 0).isPerm P0 &&
    !P1.isEmpty && (fb 1).isPerm P1 &&
    !P2.isEmpty && (fb 2).isPerm P2)).toOption == some true
#guard (do
  let f : List (Int64 × (Int64 × Int64) × (Int64 × Int64)) ← prog.qF.map Tab.toList
  let P0 ← prog.q₀.map Tab.toList
  let P1 ← prog.q₁.map Tab.toList
  let P2 ← prog.q₂.map Tab.toList
  let fb (k : Int64) := f.filterMap fun (p : Int64 × (Int64 × Int64) × (Int64 × Int64)) => if p.1 == k then some p.2 else none
  pure (!P0.isEmpty && (fb 0).isPerm P0 &&
    !P1.isEmpty && (fb 1).isPerm P1 &&
    !P2.isEmpty && (fb 2).isPerm P2)).toOption == some true

end Rel.Lang.Test.foldsLifted
