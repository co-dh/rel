module

public import Rel.Lang.PreludeRows
public import Rel.Programs.Prelude.Source
public import Rel.ObjOrder

@[expose] public section

/-! `τ : α ⟶ P(α) ≜ Λ(𝟙)` (`Programs/Prelude.lean`) means the row `τ`'s `rowDens` term, `graph fun a => [a]`: the
    result's enumeration is its singleton list. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- A singleton set's enumeration is the singleton returned by the list row. -/
@[rel_unfold Rel.Programs.prelude.τ]
theorem Tm.tauDef_row {r : Prim} (hr : r = rowOf "τ") {B : Obj} :
    Prim.den r B B.arr [] = lamDen (A := B) (B := B) (𝟙 _) := by
  subst r
  rw [Prim.den_tau]
  exact Core.Rel.ext fun a xs => (lamDen_id_iff a xs).symm

theorem Tm.τDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm ((Obj.atom .general).inst ph σ) ((Obj.atom .general).set.inst ph σ)}
    (ht : Rel.Programs.prelude.τ.body.instObj ph σ = .ok t') (a s) :
    t'.den ρ a s ↔ Prim.den (rowOf "τ") _ (.arr ((Obj.atom .general).inst ph σ)) [] a (Obj.elems s) := by
  obtain rfl : Tm.setLam (Tm.id (A := (Obj.atom .general).inst ph σ)) = t' := Except.ok.inj ht
  rw [Tm.setLam, Tm.toSet_iff]
  exact iff_of_eq (congrFun (congrFun (Tm.tauDef_row rfl).symm a) (Obj.elems s))

end Rel.Lang
