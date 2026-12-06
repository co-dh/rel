module

public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeSetify
public import Rel.Programs.Prelude

@[expose] public section

/-! `cup : P(α)×P(α) ⟶ P(α) ≜ (elems×elems) cat setify` (`Programs/Prelude.lean`): the union of two sets, the set of the joined lists.
    Its text is the composite of the rows `cat` and `setify`, so its meaning is `Λ(∋)` of the concatenation. -/

namespace Rel.Lang

open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- Union concatenates the two enumerations and takes the set of their members. -/
def Tm.cupBody (B : Obj) : Tm (.prod (.set B) (.set B)) (.set B) :=
  .comp (.comp (.pair (.comp .outl (.prim elemsRow : Tm (.set B) (.arr B))) (.comp .outr (.prim elemsRow)))
    (.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))) ((Tm.prim (rowOf "setify") : Tm (.arr B) (.arr B)).toSet)

theorem Tm.cupDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm (.prod ((Obj.atom .general).set.inst ph σ) ((Obj.atom .general).set.inst ph σ))
      ((Obj.atom .general).set.inst ph σ)}
    (ht : Rel.Programs.prelude.cup.body.instObj ph σ = .ok t') (p zs) :
    t'.den ρ p zs ↔ lamDen memDen (p.1.1 ++ p.2.1) zs.1 := by
  obtain rfl : Tm.cupBody ((Obj.atom .general).inst ph σ) = t' := Except.ok.inj ht
  simp only [Tm.cupBody, Tm.den, Core.Rel.comp, Relation.Comp, Tm.toSet_iff, Prim.den_elemsRow, Prim.den_cat, Prim.den_setify,
    Core.Rel.rpair, Core.Rel.graph, elemsDen]
  constructor
  · rintro ⟨_, ⟨⟨l, r⟩, ⟨⟨_, rfl, h1⟩, _, rfl, h2⟩, rfl⟩, h⟩
    simp only at h1 h2; subst h1 h2; exact h
  · intro h
    exact ⟨_, ⟨(p.1.1, p.2.1), ⟨⟨_, rfl, rfl⟩, _, rfl, rfl⟩, rfl⟩, h⟩

end Rel.Lang
