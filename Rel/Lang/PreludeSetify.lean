module

public import Rel.Lang.PreludeRows
public import Rel.Programs.Prelude

@[expose] public section

/-! `setify : [α] ⟶ P(α) ≜ Λ(∋)` (`Programs/Prelude.lean`) means the row `setify`'s `rowDens` term, `lamDen memDen`
    (B10b): its result carries the ascending-list proof. -/

namespace Rel.Lang

open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- The existing list kernel returns the canonical enumeration of its input. -/
theorem Prim.den_setify {B : Obj} : Prim.den (rowOf "setify") (.arr B) (.arr B) [] = lamDen memDen := by
  have hs : (rowOf "setify").sig = ([], .list (.var {} "B"), .list (.var {} "B")) := rfl
  have ho : (rowOf "setify").objs (.arr B) (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "setify").sym) =
      some ⟨RowCode.setify, fun σ _ => lamDen (memDen (A := σ₁ σ))⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; rw [dif_pos ⟨rfl, rfl⟩]; rfl

/-- The prelude's setification and the fused list row have the same set reading. -/
theorem Tm.setifyDef_row (ρ : Val) {B : Obj} (xs : (Obj.arr B).El) (s : (Obj.set B).El) :
    (Tm.setLam (.mem : Tm (.arr B) B)).den ρ xs s ↔ Prim.den (rowOf "setify") (.arr B) (.arr B) [] xs s.1 := by
  rw [Tm.setLam, Tm.toSet_iff, Prim.den_setify]
  rfl

theorem Tm.setifyDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm ((Obj.atom .general).arr.inst ph σ) ((Obj.atom .general).set.inst ph σ)}
    (ht : Rel.Programs.prelude.setify.body.instObj ph σ = .ok t') (xs s) :
    t'.den ρ xs s ↔ Prim.den (rowOf "setify") _ (.arr ((Obj.atom .general).inst ph σ)) [] xs s.1 := by
  obtain rfl : Tm.setLam (.mem : Tm (.arr ((Obj.atom .general).inst ph σ)) _) = t' := Except.ok.inj ht
  exact Tm.setifyDef_row ρ xs s

end Rel.Lang
