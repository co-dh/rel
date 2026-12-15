module

public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeSetify
public import Rel.Programs.Prelude

@[expose] public section

/-! `cup : P(α)×P(α) ⟶ P(α) ≜ (elems×elems) cat setify` (`Programs/Prelude.lean`): the union of two sets, the set of the joined lists.
    Its text is the composite of the rows `cat` and `setify`, so its meaning is `Λ(∋)` of the concatenation. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

theorem Tm.cupDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm (.prod ((Obj.atom .general).set.inst ph σ) ((Obj.atom .general).set.inst ph σ))
      ((Obj.atom .general).set.inst ph σ)}
    (ht : Rel.Programs.prelude.cup.body.instObj ph σ = .ok t') (p zs) :
    t'.den ρ p zs ↔ lamDen memDen (Obj.elems p.1 ++ Obj.elems p.2) (Obj.elems zs) := by
  obtain rfl : Tm.cupBody ((Obj.atom .general).inst ph σ) = t' := Except.ok.inj ht
  exact Tm.cupBody_den ρ p zs

end Rel.Lang
