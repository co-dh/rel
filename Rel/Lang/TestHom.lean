module

public import Rel.Lang.Hom
public import Rel.Core.Cat

@[expose] public section

/-! `Rel.Prog`'s notation beside Lean's and Mathlib's own readings of the same tokens (`⟶ 𝟙 ⟨,⟩ [,] × +`). -/

open Rel Rel.Prog
open Rel.Obj (L P)
variable {A B C : Obj}
example (R : A ⟶ B) (S : B ⟶ C) : A ⟶ C := R ≫ S
example (R : A ⟶ B) : dom (Λ R) ≤ 𝟙 := inf_le_left
example (R : A ⟶ B) : L A ⟶ L B := L R
example (R : A ⟶ B) : L (L A) ⟶ P (L (L B)) := Λ (L (L R)) ≫ elems ≫ ∋ ≫ Λ 𝟙
example (R : C ⟶ A) (S : C ⟶ B) : C ⟶ A × B := ⟨R, S⟩
example (R : A ⟶ C) (S : B ⟶ C) : A + B ⟶ C := [R, S]
example (R : A ⟶ C) (S : B ⟶ C) : (A + B) × A ⟶ C × A := [R, S] × 𝟙
example (R : A ⟶ C) (S : B ⟶ C) : A + B ⟶ C := [R ≫ inl, S ≫ inr] ≫ [𝟙, 𝟙]
-- Lean's own readings still elaborate in the scope
example : Nat × Nat := ⟨1, 2⟩
example : List Nat := [1, 2]
example : Nat := 1 + 2
example (α : Type) : α → α → Prop := 𝟙
open CategoryTheory in
example (𝒞 : Type) [Category 𝒞] (X Y : 𝒞) (f : X ⟶ Y) : X ⟶ Y := f
