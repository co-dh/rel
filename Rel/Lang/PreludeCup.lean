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
  .comp (.comp (.pair (.comp .outl (.prim elemsRow)) (.comp .outr (.prim elemsRow))) (.prim (rowOf "cat")))
    ((Tm.prim (rowOf "setify")).toSet)

theorem Tm.cupDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm (.prod ((Obj.atom .general).set.inst ph σ) ((Obj.atom .general).set.inst ph σ))
      ((Obj.atom .general).set.inst ph σ)}
    (ht : Rel.Programs.prelude.cup.body.instObj ph σ = .ok t') (p zs) :
    t'.den ρ p zs ↔ lamDen memDen (p.1.1 ++ p.2.1) zs.1 := by
  obtain rfl : Tm.cupBody ((Obj.atom .general).inst ph σ) = t' := Except.ok.inj ht
  simp only [Tm.cupBody, Tm.den_comp_eq, Core.Rel.comp_apply, Tm.toSet_iff, Tm.den,
    Prim.den_elemsRow, Prim.den_cat, Prim.den_setify, Core.Rel.rpair, Core.Rel.graph, elemsDen]
  simp

end Rel.Lang
