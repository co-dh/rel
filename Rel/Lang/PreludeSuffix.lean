module

public import Rel.Lang.PreludeRows
public import Rel.Programs.Prelude

@[expose] public section

/-! `suffix : [α] ⟶ [α] ≜ cat° π₂` (`Programs/Prelude.lean`) means the row `suffix`'s `rowDens` term, `ys <:+ xs`
    (B10b): the definition's term is built here, `cat°` as the row `uncat` its `conv` names. -/

namespace Rel.Lang

open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- The prelude's `suffix = cat° π₂` at `[B] ⟶ [B]`. -/
def Tm.suffixDef (B : Obj) : Tm (.arr B) (.arr B) := .comp (B := .prod (.arr B) (.arr B)) (.prim (rowOf "uncat")) .outr

/-- **The row `suffix` is `<:+`**: `ys` is the second half of a split of `xs`. -/
theorem Prim.den_suffix {B : Obj} : Prim.den (rowOf "suffix") (.arr B) (.arr B) [] = splitDen false B.El := by
  have hs : (rowOf "suffix").sig = ([], .list (.var {} "B"), .list (.var {} "B")) := rfl
  have ho : (rowOf "suffix").objs (.arr B) (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "suffix").sym) = some ⟨RowCode.suffix, fun σ _ => splitDen false (σ₁ σ).El⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]; rfl

theorem Prim.den_suffix_iff {B : Obj} (xs ys : Obj.El (.arr B)) :
    Prim.den (rowOf "suffix") (.arr B) (.arr B) [] xs ys ↔ (ys <:+ xs) := by
  rw [Prim.den_suffix]; exact splitDen_iff _ xs ys

/-- **The definition of `suffix` means the row**: `ys` is the second half of a split of `xs`. -/
theorem Tm.suffixDef_row (ρ : Val) {B : Obj} (xs ys : Obj.El (.arr B)) :
    (Tm.suffixDef B).den ρ xs ys ↔ Prim.den (rowOf "suffix") (.arr B) (.arr B) [] xs ys := by
  rw [Prim.den_suffix_iff]
  simp only [Tm.suffixDef, Tm.den, Prim.den_uncat, Core.Rel.comp, Core.Rel.graph]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, hp.symm⟩
  · rintro ⟨t, ht⟩; exact ⟨(t, ys), ht.symm, rfl⟩

/-- **`suffix`'s text means the row** (Q3 = H, as `Tm.domDef_den`): the body the prelude elaborates,
    `prelude.suffix.body`, at any objects `σ` (`Tm.instObj`), means the row there. -/
theorem Tm.suffixDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val) {t' : Tm ((Obj.atom .general).arr.inst ph σ)
    ((Obj.atom .general).arr.inst ph σ)} (ht : Rel.Programs.prelude.suffix.body.instObj ph σ = .ok t')
    (xs ys : Obj.El ((Obj.atom .general).arr.inst ph σ)) :
    t'.den ρ xs ys ↔ Prim.den (rowOf "suffix") ((Obj.atom .general).arr.inst ph σ) ((Obj.atom .general).arr.inst ph σ)
      [] xs ys := by
  obtain rfl : Tm.suffixDef ((Obj.atom .general).inst ph σ) = t' := Except.ok.inj ht
  exact Tm.suffixDef_row ρ xs ys

end Rel.Lang
