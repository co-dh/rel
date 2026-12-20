module

public import Rel.Programs.Prelude.Lean
public import Rel.Lang.Laws.Elems
public import Rel.Lang.PreludeRows

@[expose] public section

/-! The binding theorems of the fused rows (den-functor design step 4d, §3.2): a row `r` whose `Prim.prelude` names
    the definition `d` means `d` at the objects the row runs at, `Prim.den r A B ss = d …`. They are leaves (any
    tactic): the leaf law `Prim.den_<r>` gives the row's meaning; where `d` unfolds to it (`dom`, `ran`, `pull`,
    `setify`) that is all, elsewhere a fact about the meaning remains, one per row (`nil`: two laws; `est`: the calc
    `estList`; `filter`: `snoc`'s and `cat`'s first), so no single unfolding yields them all. The plan case
    "definition call ↦ row" cites one with `d.src` at the call's valuation. `TestPreludeBind` enumerates the
    obligations from `prims`. -/

namespace Rel.Lang

open Rel.Prog Rel.Prelude

/-- `nil ≜ Λ(⊥) elems` is the row `nil` at every object: the empty set's array is `[]` (`lamDen_bot`). -/
theorem Prim.den_nilRow_def {A B : Obj} : Prim.den nilRow A (.arr B) [] = (nil : A ⟶ B.L) := by
  rw [Prim.den_nilRow, nil, Λ, elems, Relation.comp_assoc, lamDen_elems, lamDen_bot]

/-- `est` of a list's set is the row `est` on the list given `Q` as its pair test `cor(Q)` (`Rel.Prelude.estList`):
    the definition is on `P(B)`, the row on `[B]`, so it binds through `setify`. -/
theorem Prim.den_estRow_def {B : Obj} (Q : B ⟶ B) :
    Prim.den estRow (.arr B) B [⟨.prod B B, .prod B B, dom (π₁ ≫ Q ⊓ π₂)⟩] = setify ≫ est Q := by
  rw [Prim.den_estRow, estList]; rfl

/-- `dom`, `ran`, `pull`, `setify`: the definition unfolds to the leaf law's meaning, so the theorem is the leaf law. -/
theorem Prim.den_domRow_def {A B : Obj} (T : A ⟶ B) : Prim.den domRow A A [⟨A, B, T⟩] = dom T := by
  rw [Prim.den_domRow]; rfl

theorem Prim.den_ranRow_def {A B : Obj} (T : A ⟶ B) : Prim.den ranRow B B [⟨A, B, T⟩] = ran T := by
  rw [Prim.den_ranRow]; rfl

theorem Prim.den_pullRow_def {A B : Obj} (f : A ⟶ B) (Q : B ⟶ B) :
    Prim.den pullRow A A [⟨A, B, f⟩, ⟨B, B, Q⟩] = pull f Q := by
  rw [Prim.den_pullRow]; rfl

theorem Prim.den_setifyRow_def {B : Obj} : Prim.den setifyRow (.arr B) (.set B) [] = (setify : B.L ⟶ B.P) := by
  rw [Prim.den_setify]; rfl

end Rel.Lang
