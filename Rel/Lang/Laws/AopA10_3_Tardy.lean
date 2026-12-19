module

public import Rel.Lang.Laws.Map
public import Rel.Lang.Laws.AopA9_3_Bracket

@[expose] public section

/-! # Laws of freyd §10.3 `AOP/A10_3_Tardy.lean` that name no relator, on the concrete core

`Rel.Lang.Tm.<name>_den` is the law of the freyd declaration `<name>` read off `Tm.den`; `Rel/Programs/Aop/A10_3_Tardy.lean`
states it as `theorem <name> … by Rel.Lang.Tm.<name>_den`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- A step `Y` after a refinement `P ≤ H` keeps it: `P Y ≤ H Y`. `pick_branch_le` is this at `P = pick`,
    `H = Λ(arm₂ β°) est(Q')` and `Y = (X×𝟙) arm₂ α`. -/
theorem Tm.pickBranchLe_den {A B C : Obj} {P H : Tm A B} {Y : Tm B C} (ρ : Val) (h : P.den ρ ≤ H.den ρ) :
    (Tm.comp P Y).den ρ ≤ (Tm.comp H Y).den ρ :=
  fun a c ⟨b, hb, hy⟩ => ⟨b, h a b hb, hy⟩

/-- `inr [Z,P] = P`: the second arm of a junction. -/
theorem Tm.gInr_den {A B C : Obj} {Z : Tm A C} {P : Tm B C} (ρ : Val) :
    (Tm.comp Tm.inr (Tm.join (Tm.comp Tm.inl.conv Z) (Tm.comp Tm.inr.conv P))).den ρ = P.den ρ := by
  simp only [Tm.den]
  refine Core.Rel.ext fun b c => ?_
  constructor
  · rintro ⟨s, (hs : s = Sum.inr b), h | h⟩
    · obtain ⟨x, (hx : s = Sum.inl x), _⟩ := h
      exact absurd (hs.symm.trans hx) Sum.inr_ne_inl
    · obtain ⟨y, (hy : s = Sum.inr y), hp⟩ := h
      obtain rfl := Sum.inr.inj (hs.symm.trans hy)
      exact hp
  · intro hp
    exact ⟨Sum.inr b, rfl, Or.inr ⟨b, rfl, hp⟩⟩

end Rel.Lang
