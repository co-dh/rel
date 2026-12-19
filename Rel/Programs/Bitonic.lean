module

public import Rel.Lang.RelCompile
public import Rel.Programs.Prelude.Lean
public import Rel.Lang.Laws.FoldUP

@[expose] public section

/-! # Bitonic tours (B&dM §8.6)

Companion §8.6 (tour-defn; B&dM pp.211-215): a journey is a cons-list of cities of length at least two, `μ(F)` at
`F(X) = (C × C) + C × X`. That datatype is `[C] × (C × C)`, the cities in front of the last two (`[a₀, …, aₙ]` is
`([a₀, …, aₙ₋₂], (aₙ₋₁, aₙ))`), and its fold the parametrised right fold `⦇e, f⦈ʳₚ` with the parameter `C × C`
(`foldRPInitial`), so no object is added. A tour is a pair of journeys, the outward one and the return; the
specification step puts each city in front of one of the two. -/

rel_module

namespace Rel.Programs.Bitonic
open Rel Rel.Prog Rel.Prelude

variable {C : Obj}

/-- a journey: the cities in front of the last two -/
abbrev Journey (C : Obj) : Obj := C.L × (C × C)
/-- a bitonic tour: the outward journey and the return -/
abbrev Tour (C : Obj) : Obj := Journey C × Journey C

/-- tour-defn: `wrap (a, b) = [a, b]` -/
def wrap : C × C ⟶ Journey C := ⟨Row.nil, 𝟙⟩
/-- tour-defn: `cons (a, x) = [a] ⧺ x` -/
def jcons : C × Journey C ⟶ Journey C := ⟨⟨π₁, π₂ ≫ π₁⟩ ≫ cons, π₂ ≫ π₂⟩
/-- the journeys' algebra `α = [wrap, cons]` -/
def α : Obj.F (C × C) (Journey C) C ⟶ Journey C := [wrap, jcons]

/-- tour-defn: `replaceHead = (𝟙 × α°) dist F(π₂) α`, the first city replaced by `a`: `α°` splits the journey into
    its last two cities (`inl`) or its first city and the rest (`inr`) -/
def replaceHead : C × Journey C ⟶ Journey C :=
  ⟨π₁, π₂ ≫ α° ≫ inl° ≫ π₂⟩ ≫ wrap ⊔ ⟨π₁, π₂ ≫ α° ≫ inr° ≫ π₂⟩ ≫ jcons

/-- tour-defn: `start (a, b) = ([a, b], [a, b])` -/
def start : C × C ⟶ Tour C := wrap ≫ ⟨𝟙, 𝟙⟩
/-- tour-defn: `dropl (a, (x, y)) = (replaceHead (a, x), [a] ⧺ y)` -/
def dropl : C × Tour C ⟶ Tour C := ⟨⟨π₁, π₂ ≫ π₁⟩ ≫ replaceHead, ⟨π₁, π₂ ≫ π₂⟩ ≫ jcons⟩
/-- tour-defn: `dropr (a, (x, y)) = ([a] ⧺ x, replaceHead (a, y))` -/
def dropr : C × Tour C ⟶ Tour C := ⟨⟨π₁, π₂ ≫ π₁⟩ ≫ jcons, ⟨π₁, π₂ ≫ π₂⟩ ≫ replaceHead⟩

/-- tour-defn: the specification step `[start, dropl ∪ dropr]` -/
def spec : Obj.F (C × C) (Tour C) C ⟶ Tour C := [start, dropl ⊔ dropr]

/-- companion tour-laws (B&dM p.215): the thinned step `cpL ⟨list [start, dropl], list [start, dropr]⟩ merge(⊤)
    thinL(Q)`: every candidate tour with the city in front of either journey, thinned by `Q` (`merge ⊤` keeps both
    lists, as `P ≜ ⊤` sorts nothing). -/
def step (Q : Tour C ⟶ Tour C) : Obj.F (C × C) (Tour C).L C ⟶ (Tour C).L :=
  (Rel.Lang.listPlusCp (C × C) C).cpL ≫ ⟨L [start, dropl], L [start, dropr]⟩ ≫ merge ⊤ ≫ thinL Q

/-- tour-defn: the program, the thinned fold minimised by `R` (`minL(R) = setify est(R)`) -/
def tour (Q R : Tour C ⟶ Tour C) : Journey C ⟶ Tour C := ⦇inl ≫ step Q, inr ≫ step Q⦈ʳₚ ≫ setify ≫ est R

end Rel.Programs.Bitonic
