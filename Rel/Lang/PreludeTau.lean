module

public import Rel.Lang.PreludeRows
public import Rel.Programs.Prelude
public import Rel.ObjOrder

@[expose] public section

/-! `τ : α ⟶ P(α) ≜ Λ(𝟙)` (`Programs/Prelude.lean`) means the row `τ`'s `rowDens` term, `graph fun a => [a]`: the
    result's enumeration is its singleton list. -/

namespace Rel.Lang

open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- A singleton set's enumeration is the singleton returned by the list row. -/
theorem Tm.tauDef_row (ρ : Val) {B : Obj} (a : B.El) (s : (Obj.set B).El) :
    (Tm.setLam (Tm.id (A := B))).den ρ a s ↔ Prim.den (rowOf "τ") B (.arr B) [] a s.1 := by
  rw [Tm.setLam, Tm.toSet_iff, Prim.den_tau]
  exact lamDen_id_iff a s.1

theorem Tm.τDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm ((Obj.atom .general).inst ph σ) ((Obj.atom .general).set.inst ph σ)}
    (ht : Rel.Programs.prelude.τ.body.instObj ph σ = .ok t') (a s) :
    t'.den ρ a s ↔ Prim.den (rowOf "τ") _ (.arr ((Obj.atom .general).inst ph σ)) [] a s.1 := by
  obtain rfl : Tm.setLam (Tm.id (A := (Obj.atom .general).inst ph σ)) = t' := Except.ok.inj ht
  exact Tm.tauDef_row ρ a s

end Rel.Lang
