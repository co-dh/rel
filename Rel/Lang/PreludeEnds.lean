module

public import Rel.Lang.PreludeMerge

@[expose] public section

/-! `Tm.single`, `(at(0)τ ∩ 𝟙)`, the coreflexive of the one-element lists, and its meaning. -/

namespace Rel.Lang

open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/--`(at(0)τ ∩ 𝟙)` keeps the one-element lists. -/
def Tm.single (B : Obj) : Tm (.arr B) (.arr B) := .meet (.comp (Tm.headAt (B := B)) (.prim (rowOf "τ"))) .id

theorem Tm.single_den (ρ : Val) {B : Obj} (l l' : Obj.El (.arr B)) :
    (Tm.single B).den ρ l l' ↔ (∃ a, l = [a]) ∧ l' = l := by
  simp only [Tm.single, Tm.den, Prim.den_tau, Core.Rel.comp, Relation.Comp, Core.Rel.inter, Pi.inf_apply, inf_Prop_eq, Core.Rel.id, Tm.headAt_den]
  constructor
  · rintro ⟨⟨b, _, rfl⟩, rfl⟩
    exact ⟨⟨b, rfl⟩, rfl⟩
  · rintro ⟨⟨a, rfl⟩, rfl⟩
    exact ⟨⟨a, ⟨Nat.zero_lt_one, rfl⟩, rfl⟩, rfl⟩

end Rel.Lang
