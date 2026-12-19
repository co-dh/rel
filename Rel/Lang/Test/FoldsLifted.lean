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
-- a step with closed parts: `G`, `∼R ⊓ G` (a complement, so `⊤`), `dom R`, `⟨π₁,π₁⟩`, each keyed on the pairs a
-- round meets
def q (R : X ⟶ X) : X × X ⟶ X × X :=
  ran (ℓ ≫ ⦇δ, π₁ ≫ (𝟙 × G) ⊔ π₁ ≫ (𝟙 × (Rᶜ ⊓ G)) ⊔ π₁ ≫ (𝟙 × dom R) ⊔ π₁ ≫ ⟨π₁, π₁⟩⦈)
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
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.p.den`: simp leaves the run term's side with [Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.q.den`: simp leaves the run term's side with [Prod.snd, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.pF.den`: simp leaves the run term's side with [Prod.snd, Rel.Lang.foldIDen, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.p₀.den`: simp leaves the run term's side with [Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.p₁.den`: simp leaves the run term's side with [Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.p₂.den`: simp leaves the run term's side with [Prod.snd]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.qF.den`: simp leaves the run term's side with [Prod.snd, Rel.Lang.foldIDen, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff, Rel.Lang.flatDen]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.q₀.den`: simp leaves the run term's side with [Prod.snd, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.q₁.den`: simp leaves the run term's side with [Prod.snd, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
---
warning: #rel_compile: no `Rel.Lang.Test.foldsLifted.q₂.den`: simp leaves the run term's side with [Prod.snd, SDiff.sdiff, Pi.instSDiff, BooleanAlgebra.toSDiff]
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
