module

public import Rel.Core.Relator
public import Rel.Core.Allegory

@[expose] public section

/-! The calc patterns of `doc/calc-lean.zh.typ` over `Core.Rel`: `grw` rewrites an inclusion under `≫`, `[R,S]` and a
relator map through the `@[gcongr]` monotonicity lemmas, and `simp only [Relation.comp_assoc]` re-brackets. -/

namespace Rel.CoreCalcTest
open Rel.Core
open scoped Rel.Core.Rel
open Rel.Core.Rel (junc inl inr rprodMap)

variable {α β γ δ : Type} (M : MonoRelator)

example (A : _root_.Rel α β) (R R' : _root_.Rel β γ) (B : _root_.Rel γ δ) (h : R ≤ R') : A ≫ R ≫ B ≤ A ≫ R' ≫ B := by
  grw [h]

example (R R' : _root_.Rel α γ) (S : _root_.Rel β δ) (T : _root_.Rel γ δ) (h : R ≤ R') :
    junc (R ≫ T) S ≤ junc (R' ≫ T) S := by
  grw [h]

example (A : _root_.Rel α (M.F β)) (R R' : _root_.Rel β γ) (h : R ≤ R') : A ≫ M.map R ≤ A ≫ M.map R' := by
  grw [h]

example (R R' : _root_.Rel α β) (S : _root_.Rel γ δ) (h : R ≤ R') : rprodMap R S ≤ rprodMap R' S := by
  grw [h]

example (A : _root_.Rel α β) (R : _root_.Rel β γ) (B : _root_.Rel γ δ) : (A ≫ R) ≫ B = A ≫ (R ≫ B) := by
  simp only [Relation.comp_assoc]

/-- The `zipFLax2` step: a law in the middle of a chain, re-bracketed so `comp_mono` meets it. -/
example (A : _root_.Rel α β) (Z : _root_.Rel β γ) (B : _root_.Rel γ δ) (P : _root_.Rel α γ) (h : A ≫ Z ≤ P) :
    A ≫ Z ≫ B ≤ P ≫ B := by
  simpa only [Relation.comp_assoc] using Rel.comp_mono h (le_refl B)

section Class
open CategoryTheory Allegory
variable {C : Type} [Category C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [Allegory C] {X Y Z W : C}

/-- `rel_step` at the class level: `Category.assoc` splits `h`'s `R ≫ S` inside `R ≫ S ≫ U`, so `h` is whiskered. -/
example (R : X ⟶ Y) (S : Y ⟶ Z) (T : X ⟶ Z) (U : Z ⟶ W) (h : R ≫ S ≤ T) : R ≫ S ≫ U ≤ T ≫ U := by
  rel_step [] h

/-- … and under `°`, which `rel_recip` pushes inward before `h` is tried. -/
example (R : X ⟶ Y) (S : Y ⟶ Z) (T : X ⟶ Z) (U : Z ⟶ W) (h : R ≫ S ≤ T) : (R ≫ S ≫ U)° ≤ (T ≫ U)° := by
  rel_step [] h

end Class

end Rel.CoreCalcTest
