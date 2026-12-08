module

public import Rel.Lang.PreludeRows
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `suffix : [α] ⟶ [α] ≜ cat° π₂` (`Programs/Prelude.lean`) means the row `suffix`'s `rowDens` term, `ys <:+ xs`
    (B10b): the definition's term is built here, `cat°` as the row `uncat` its `conv` names. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- The prelude's `suffix = cat° π₂` at `[B] ⟶ [B]`. -/
def Tm.suffixDef (B : Obj) : Tm (.arr B) (.arr B) := .comp (B := .prod (.arr B) (.arr B)) (.prim (rowOf "uncat")) .outr

/-- **The row `suffix` is `<:+`**: `ys` is the second half of a split of `xs`. -/
theorem Prim.den_suffix {B : Obj} : Prim.den (rowOf "suffix") (.arr B) (.arr B) [] = splitDen false B.El :=
  Prim.den_splitRow false

theorem Prim.den_suffix_iff {B : Obj} (xs ys : Obj.El (.arr B)) :
    Prim.den (rowOf "suffix") (.arr B) (.arr B) [] xs ys ↔ (ys <:+ xs) := by
  rw [Prim.den_suffix]; exact splitDen_iff _ xs ys

/-- The row `suffix` means `cat° π₂`. -/
@[rel_unfold Rel.Programs.prelude.suffix]
theorem Tm.suffixDef_row {r : Prim} (hr : r = rowOf "suffix") {B : Obj} :
    Prim.den r B.arr B.arr [] =
      Prim.den (rowOf "uncat") B.arr (.prod B.arr B.arr) [] ∘r graph Prod.snd := by
  subst r
  refine (Prim.den_splitRow false (A := B)).trans ?_
  rw [Prim.den_uncat]
  rfl

/-- **`suffix`'s text means the row** (Q3 = H, as `Tm.domDef_den`): the body the prelude elaborates,
    `prelude.suffix.body`, at any objects `σ` (`Tm.instObj`), means the row there. -/
theorem Tm.suffixDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val) {t' : Tm ((Obj.atom .general).arr.inst ph σ)
    ((Obj.atom .general).arr.inst ph σ)} (ht : Rel.Programs.prelude.suffix.body.instObj ph σ = .ok t')
    (xs ys : Obj.El ((Obj.atom .general).arr.inst ph σ)) :
    t'.den ρ xs ys ↔ Prim.den (rowOf "suffix") ((Obj.atom .general).arr.inst ph σ) ((Obj.atom .general).arr.inst ph σ)
      [] xs ys := by
  obtain rfl : Tm.suffixDef ((Obj.atom .general).inst ph σ) = t' := Except.ok.inj ht
  exact iff_of_eq (congrFun (congrFun (Tm.suffixDef_row rfl).symm xs) ys)

end Rel.Lang
