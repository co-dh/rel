module

public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeCat
public import Rel.Lang.PreludeTau
public import Rel.Programs.Prelude.Source

@[expose] public section

/-! `snoc : [α]×α ⟶ [α] ≜ (𝟙×τ) cat` (`Programs/Prelude.lean`) means the row `snoc`'s `rowDens` term `xs ++ [x]`
    (B10b): the definition's term is the rows `τ` and `cat` composed, `τ` making the one-element list of `x`. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- `snoc` at `[B]×B ⟶ [B]`: `prelude.snoc.body` as the term the elaborator builds, `(𝟙×τ)` as `⟨π₁ 𝟙, π₂ τ⟩`. -/
def Tm.snocDef (B : Obj) : Tm (.prod (.arr B) B) (.arr B) :=
  .comp (.pair (.comp .outl .id) (.comp .outr (.prim (rowOf "τ") : Tm B (.arr B)))) (.prim (rowOf "cat") : Tm (.prod (.arr B) (.arr B)) (.arr B))

/-- **The definition of `snoc` means the row**: `zs` is `xs ++ [x]`. -/
@[rel_unfold Rel.Programs.prelude.snoc]
theorem Tm.snocDef_row {B : Obj} :
    Prim.den (rowOf "snoc") (.prod B.arr B) B.arr [] =
      rpair (graph Prod.fst) (graph Prod.snd ∘r Prim.den (rowOf "τ") B B.arr []) ∘r
        Prim.den (rowOf "cat") (.prod B.arr B.arr) B.arr [] := by
  rw [Prim.den_snoc, Prim.den_tau, Prim.den_cat]
  apply Core.Rel.ext
  rintro ⟨xs, x⟩ ys
  simp [Core.Rel.rpair, Core.Rel.graph, Relation.Comp]

/-- **`snoc`'s text means the row** (Q3 = G): `prelude.snoc.body` at any objects `σ` means `snoc` there. -/
theorem Tm.snocDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm (Obj.prod (Obj.arr ((Obj.atom .general).inst ph σ)) ((Obj.atom .general).inst ph σ))
      (Obj.arr ((Obj.atom .general).inst ph σ))}
    (ht : Rel.Programs.prelude.snoc.body.instObj ph σ = .ok t') (p zs) :
    t'.den ρ p zs ↔ Prim.den (rowOf "snoc") (.prod (.arr ((Obj.atom .general).inst ph σ)) ((Obj.atom .general).inst ph σ))
      (.arr ((Obj.atom .general).inst ph σ)) [] p zs := by
  obtain rfl : Tm.snocDef _ = t' := Except.ok.inj ht
  simp only [Tm.snocDef, Tm.den, Relation.comp_eq]
  exact iff_of_eq (congrFun (congrFun Tm.snocDef_row.symm p) zs)

end Rel.Lang
