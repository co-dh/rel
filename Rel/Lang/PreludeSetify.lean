module

public import Rel.Lang.PreludeRows
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `setify : [α] ⟶ P(α) ≜ Λ(∋)` (`Programs/Prelude.lean`) means the row `setify`'s `rowDens` term, `lamDen memDen`
    (B10b): its result carries the ascending-list proof. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- The existing list kernel returns the canonical enumeration of its input. -/
@[rel_unfold Rel.Programs.prelude.setify]
theorem Prim.den_setify {B : Obj} : Prim.den (rowOf "setify") (.arr B) (.arr B) [] = lamDen memDen := by
  have hs : (rowOf "setify").sig = ([], .list (.var {} "B"), .list (.var {} "B")) := rfl
  have ho : (rowOf "setify").objs (.arr B) (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "setify").sym) =
      some ⟨RowCode.setify, fun σ _ => lamDen (memDen (A := σ₁ σ))⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]; rfl

/-- The prelude's setification and the fused list row have the same set reading. -/
theorem Tm.setifyDef_row (ρ : Val) {B : Obj} (xs : (Obj.arr B).El) (s : (Obj.set B).El) :
    (Tm.setLam (.mem : Tm (.arr B) B)).den ρ xs s ↔ Prim.den (rowOf "setify") (.arr B) (.arr B) [] xs s.1 := by
  rw [Tm.setLam, Tm.toSet_iff, Prim.den_setify]
  rfl

/-- `r`'s target array is strictly ascending wherever it relates: what `Prim.sorted` claims. -/
def Prim.Sorted (r : Prim) : Prop :=
  ∀ (A B : Obj) (a : A.El) (l : (Obj.arr B).El), Prim.den r A (.arr B) [] a l → List.Pairwise B.lt l

theorem Prim.tau_sorted : (rowOf "τ").Sorted := by
  intro A B a l h
  have hf : rowDens.find? (·.1.sym == (rowOf "τ").sym) = some ⟨RowCode.tau, fun _ _ a Y => Y = [a]⟩ := rfl
  unfold Prim.den at h; rw [hf] at h; simp only [List.map_nil] at h
  cases ho : (rowOf "τ").objs A (.arr B) [] with
  | none => rw [ho] at h; exact h.elim
  | some σ =>
    rw [ho] at h; dsimp only at h
    by_cases hty : (RowCode.tau.ty σ).1 = A ∧ (RowCode.tau.ty σ).2 = .arr B
    · rw [dif_pos hty] at h
      obtain ⟨h1, h2⟩ := hty
      simp only [RowCode.tau] at h1 h2
      subst h1; cases h2
      have e : l = [a] := h
      subst e; simp
    · rw [dif_neg hty] at h; exact h.elim

theorem Prim.setify_sorted : (rowOf "setify").Sorted := by
  intro A B a l h
  have hf : rowDens.find? (·.1.sym == (rowOf "setify").sym) =
      some ⟨RowCode.setify, fun σ _ => lamDen (memDen (A := σ₁ σ))⟩ := rfl
  unfold Prim.den at h; rw [hf] at h; simp only [List.map_nil] at h
  cases ho : (rowOf "setify").objs A (.arr B) [] with
  | none => rw [ho] at h; exact h.elim
  | some σ =>
    rw [ho] at h; dsimp only at h
    by_cases hty : (RowCode.setify.ty σ).1 = A ∧ (RowCode.setify.ty σ).2 = .arr B
    · rw [dif_pos hty] at h
      obtain ⟨h1, h2⟩ := hty
      simp only [RowCode.setify] at h1 h2
      subst h1; cases h2
      exact ((lamDen_iff _ a l).1 h).1
    · rw [dif_neg hty] at h; exact h.elim

/-- **Every row with `sorted` has an ascending target**: the obligations enumerated from `prims` itself, so a row that
    sets `sorted` without a proof here fails `rfl`. -/
theorem Prim.sorted_ok (r : Prim) (hr : r ∈ prims) (hs : r.sorted = true) : r.Sorted := by
  have e : prims.filter (·.sorted) = [rowOf "τ", rowOf "setify"] := rfl
  have h := List.mem_filter.2 ⟨hr, hs⟩
  rw [e] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact Prim.tau_sorted
  · exact Prim.setify_sorted

theorem Tm.setifyDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm ((Obj.atom .general).arr.inst ph σ) ((Obj.atom .general).set.inst ph σ)}
    (ht : Rel.Programs.prelude.setify.body.instObj ph σ = .ok t') (xs s) :
    t'.den ρ xs s ↔ Prim.den (rowOf "setify") _ (.arr ((Obj.atom .general).inst ph σ)) [] xs s.1 := by
  obtain rfl : Tm.setLam (.mem : Tm (.arr ((Obj.atom .general).inst ph σ)) _) = t' := Except.ok.inj ht
  exact Tm.setifyDef_row ρ xs s

end Rel.Lang
