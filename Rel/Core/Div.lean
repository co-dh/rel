/-
  Division on the concrete core (Freyd §2.31, §2.312): `rdiv R S` is right division and `ldiv` left division.
-/
module

public import Rel.Core.Order
public import Rel.Core.Rel

-- exposed: the bodies are unfolded by the denotation proofs
@[expose] public section

namespace Rel.Core.Rel

universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

/-- Right division `R / S`: the largest `X` with `X ≫ S ⊑ R` (`le_rdiv_iff`). -/
def rdiv (R : Rel α γ) (S : Rel β γ) : Rel α β := fun a b => ∀ c, S b c → R a c

/-- Left division `R \ S = (S° / R°)°`: the largest `X` with `R ≫ X ⊑ S` (`le_ldiv_iff`). -/
def ldiv (R : Rel α β) (S : Rel α γ) : Rel β γ := (rdiv S° R°)°

@[simp] theorem rdiv_apply (R : Rel α γ) (S : Rel β γ) (a : α) (b : β) : rdiv R S a b = ∀ c, S b c → R a c := rfl

@[simp] theorem ldiv_apply (R : Rel α β) (S : Rel α γ) (b : β) (c : γ) : ldiv R S b c = ∀ a, R a b → S a c := rfl

/-- `(· ≫ S) ⊣ (· / S)` (Freyd §2.31). -/
theorem galois_rdiv (S : Rel β γ) : Galois (α := Rel α β) (· ⊑ ·) (· ⊑ ·) (· ≫ S) (rdiv · S) := fun _ _ =>
  ⟨fun h => le_iff.2 fun a b hX c hS => le_iff.1 h a c ⟨b, hX, hS⟩,
   fun h => le_iff.2 fun a c ⟨b, hX, hS⟩ => le_iff.1 h a b hX c hS⟩

/-- `(R ≫ ·) ⊣ (R \ ·)` (Freyd §2.312). -/
theorem galois_ldiv (R : Rel α β) : Galois (α := Rel β γ) (· ⊑ ·) (· ⊑ ·) (R ≫ ·) (ldiv R) := fun _ _ =>
  ⟨fun h => le_iff.2 fun b c hX a hR => le_iff.1 h a c ⟨b, hR, hX⟩,
   fun h => le_iff.2 fun a c ⟨b, hR, hX⟩ => le_iff.1 h b c hX a hR⟩

/-- `X / S` is contravariant in `S`: `Y ⊑ X / S ↔ S ⊑ Y \ X`. -/
theorem galois_div_anti (X : Rel α γ) : Galois (α := Rel β γ) (· ⊑ ·) (flip (· ⊑ ·)) (rdiv X) (ldiv · X) :=
  fun S Y => (galois_rdiv S Y X).symm.trans (galois_ldiv Y S X)

theorem isLub_union (R S : Rel α β) : IsLub (· ⊑ ·) (R ∪ S) R S := fun _ =>
  ⟨fun h => ⟨le_trans (le_union_left R S) h, le_trans (le_union_right R S) h⟩, fun h => union_le h.1 h.2⟩

theorem isLub_inter (R S : Rel α β) : IsLub (flip (· ⊑ ·)) (R ∩ S) R S := fun _ =>
  ⟨fun h => ⟨le_trans h (inter_le_left R S), le_trans h (inter_le_right R S)⟩, fun h => le_inter h.1 h.2⟩

theorem isLeast_zero : IsLeast (α := Rel α β) (· ⊑ ·) 𝟘 := zero_le

theorem eq_union_of_isLub {j R S : Rel α β} (h : IsLub (· ⊑ ·) j R S) : j = R ∪ S :=
  h.unique le_refl (fun _ _ => le_antisymm) (isLub_union R S)

theorem eq_inter_of_isLub {j R S : Rel α β} (h : IsLub (flip (· ⊑ ·)) j R S) : j = R ∩ S :=
  IsLub.unique (le := flip (· ⊑ ·)) le_refl (fun _ _ h h' => le_antisymm h' h) h (isLub_inter R S)

theorem comp_union (R : Rel α β) (S T : Rel β γ) : R ≫ (S ∪ T) = (R ≫ S) ∪ (R ≫ T) :=
  eq_union_of_isLub ((galois_ldiv R).l_lub (isLub_union S T))

theorem union_comp (R S : Rel α β) (T : Rel β γ) : (R ∪ S) ≫ T = (R ≫ T) ∪ (S ≫ T) :=
  eq_union_of_isLub ((galois_rdiv T).l_lub (isLub_union R S))

theorem comp_zero (R : Rel α β) : R ≫ (𝟘 : Rel β γ) = 𝟘 :=
  ((galois_ldiv R).l_least isLeast_zero).unique (fun _ _ => le_antisymm) isLeast_zero

theorem zero_comp (R : Rel β γ) : (𝟘 : Rel α β) ≫ R = 𝟘 :=
  ((galois_rdiv R).l_least isLeast_zero).unique (fun _ _ => le_antisymm) isLeast_zero

/-- `R / S` preserves meets in `R`. -/
theorem rdiv_inter (R R' : Rel α γ) (S : Rel β γ) : rdiv (R ∩ R') S = rdiv R S ∩ rdiv R' S :=
  eq_inter_of_isLub ((galois_rdiv S).dual.l_lub (isLub_inter R R'))

/-- `R \ S` preserves meets in `S`. -/
theorem ldiv_inter (R : Rel α β) (S S' : Rel α γ) : ldiv R (S ∩ S') = ldiv R S ∩ ldiv R S' :=
  eq_inter_of_isLub ((galois_ldiv R).dual.l_lub (isLub_inter S S'))

/-- Right adjoints compose: `X / (S₁ S₂) = (X / S₂) / S₁`. -/
theorem rdiv_comp (X : Rel α δ) (S₁ : Rel β γ) (S₂ : Rel γ δ) : rdiv X (S₁ ≫ S₂) = rdiv (rdiv X S₂) S₁ := by
  have g := (galois_rdiv (α := α) S₁).comp (galois_rdiv S₂)
  rw [← show (fun x : Rel α β => x ≫ (S₁ ≫ S₂)) = (· ≫ S₂) ∘ (· ≫ S₁) from funext fun _ => (comp_assoc ..).symm] at g
  exact congrFun ((galois_rdiv _).u_unique le_refl (fun _ _ => le_antisymm) g) X

/-- `(S₁ S₂) \ X = S₂ \ (S₁ \ X)`. -/
theorem ldiv_comp (S₁ : Rel α β) (S₂ : Rel β γ) (X : Rel α δ) : ldiv (S₁ ≫ S₂) X = ldiv S₂ (ldiv S₁ X) := by
  have g := (galois_ldiv (γ := δ) S₂).comp (galois_ldiv S₁)
  rw [← show (fun x : Rel γ δ => (S₁ ≫ S₂) ≫ x) = (S₁ ≫ ·) ∘ (S₂ ≫ ·) from funext fun _ => comp_assoc ..] at g
  exact congrFun ((galois_ldiv _).u_unique le_refl (fun _ _ => le_antisymm) g) X

/-- `R / S` turns joins in `S` into meets. -/
theorem rdiv_union (X : Rel α γ) (S S' : Rel β γ) : rdiv X (S ∪ S') = rdiv X S ∩ rdiv X S' :=
  eq_inter_of_isLub ((galois_div_anti X).l_lub (isLub_union S S'))

end Rel.Core.Rel

end
