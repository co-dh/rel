module

public import Rel.Lang.PreludeRows
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `prefix : [α] ⟶ [α] ≜ cat° π₁` (`Programs/Prelude.lean`) means the row `prefix`'s `rowDens` term, `ys <+: xs`
    (B10b): the definition's term is built here, `cat°` as the row `uncat` its `conv` names. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- The prelude's `prefix = cat° π₁` at `[B] ⟶ [B]`. -/
def Tm.prefixDef (B : Obj) : Tm (.arr B) (.arr B) := .comp (B := .prod (.arr B) (.arr B)) (.prim (rowOf "uncat")) .outl

/-- The row `prefix` means `cat° π₁`. -/
@[rel_unfold Rel.Programs.prelude.prefix]
theorem Tm.prefixDef_row {r : Prim} (hr : r = rowOf "prefix") {B : Obj} :
    Prim.den r B.arr B.arr [] =
      Prim.den (rowOf "uncat") B.arr (.prod B.arr B.arr) [] ∘r graph Prod.fst := by
  subst r
  refine (Prim.den_splitRow true (A := B)).trans ?_
  rw [Prim.den_uncat]
  rfl

/-- **`prefix`'s text means the row** (Q3 = H, as `Tm.domDef_den`): the body the prelude elaborates,
    `prelude.prefix.body`, at any objects `σ` (`Tm.instObj`), means the row there. -/
theorem Tm.prefixDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val) {t' : Tm ((Obj.atom .general).arr.inst ph σ)
    ((Obj.atom .general).arr.inst ph σ)} (ht : Rel.Programs.prelude.prefix.body.instObj ph σ = .ok t')
    (xs ys : Obj.El ((Obj.atom .general).arr.inst ph σ)) :
    t'.den ρ xs ys ↔ Prim.den (rowOf "prefix") ((Obj.atom .general).arr.inst ph σ) ((Obj.atom .general).arr.inst ph σ)
      [] xs ys := by
  obtain rfl : Tm.prefixDef ((Obj.atom .general).inst ph σ) = t' := Except.ok.inj ht
  exact iff_of_eq (congrFun (congrFun (Tm.prefixDef_row rfl).symm xs) ys)

end Rel.Lang
