/-
  Division on the concrete core (Freyd §2.31, §2.312): `rdiv R S` is right division and `ldiv` left division.
-/
module

public import Mathlib.Order.GaloisConnection.Basic
public import Rel.Core.Rel

-- exposed: the bodies are unfolded by the denotation proofs
@[expose] public section

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Core.Rel

universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

/-- Right division `R / S`: the largest `X` with `X ≫ S ≤ R` (`le_rdiv_iff`). -/
def rdiv (R : Rel α γ) (S : Rel β γ) : Rel α β := fun a b => ∀ c, S b c → R a c

/-- Left division `R \ S = (S° / R°)°`: the largest `X` with `R ≫ X ≤ S` (`le_ldiv_iff`). -/
def ldiv (R : Rel α β) (S : Rel α γ) : Rel β γ := (rdiv S° R°)°

@[simp] theorem rdiv_apply (R : Rel α γ) (S : Rel β γ) (a : α) (b : β) : rdiv R S a b = ∀ c, S b c → R a c := rfl

@[simp] theorem ldiv_apply (R : Rel α β) (S : Rel α γ) (b : β) (c : γ) : ldiv R S b c = ∀ a, R a b → S a c := rfl

/-- `(· ≫ S) ⊣ (· / S)` (Freyd §2.31). -/
theorem galois_rdiv (S : Rel β γ) : GaloisConnection (α := Rel α β) (· ∘r S) (rdiv · S) := fun _ _ =>
  ⟨fun h a b hX c hS => h a c ⟨b, hX, hS⟩, fun h a c ⟨b, hX, hS⟩ => h a b hX c hS⟩

/-- `(R ≫ ·) ⊣ (R \ ·)` (Freyd §2.312). -/
theorem galois_ldiv (R : Rel α β) : GaloisConnection (α := Rel β γ) (R ∘r ·) (ldiv R) := fun _ _ =>
  ⟨fun h b c hX a hR => h a c ⟨b, hR, hX⟩, fun h a c ⟨b, hR, hX⟩ => h b c hX a hR⟩

/-- `X / S` is contravariant in `S`: `Y ≤ X / S ↔ S ≤ Y \ X`. -/
theorem galois_div_anti (X : Rel α γ) :
    GaloisConnection (α := Rel β γ) (β := (Rel α β)ᵒᵈ) (fun S => OrderDual.toDual (rdiv X S))
      (fun Y => ldiv (OrderDual.ofDual Y) X) :=
  fun S Y => (galois_rdiv S (OrderDual.ofDual Y) X).symm.trans (galois_ldiv (OrderDual.ofDual Y) S X)

/-- `(· ≫ f) ⊣ (· ≫ f°)` for a map `f` (table 0.1a row `·f ⊣ ·f°`): the unit is `𝟙 ≤ f f°` (entire), the counit
`f° f ≤ 𝟙` (simple); their cells are `GaloisConnection.le_u_l`, `l_u_le`, `l_sup`, `u_inf`, `l_u_l_eq_l`, `u_l_u_eq_u`. -/
theorem galois_comp_map {f : Rel α β} (hE : 𝟙 α ≤ f ∘r f°) (hS : f° ∘r f ≤ 𝟙 β) :
    GaloisConnection (α := Rel γ α) (β := Rel γ β) (· ∘r f) (· ∘r f°) := fun X Y =>
  ⟨fun h => calc X = X ∘r 𝟙 α := Relation.comp_eq.symm
      _ ≤ X ∘r (f ∘r f°) := comp_mono le_rfl hE
      _ = (X ∘r f) ∘r f° := Relation.comp_assoc.symm
      _ ≤ Y ∘r f° := comp_mono h le_rfl,
   fun h => calc X ∘r f ≤ (Y ∘r f°) ∘r f := comp_mono h le_rfl
      _ = Y ∘r (f° ∘r f) := Relation.comp_assoc
      _ ≤ Y ∘r 𝟙 β := comp_mono le_rfl hS
      _ = Y := Relation.comp_eq⟩

/-- `(f° ≫ ·) ⊣ (f ≫ ·)` for a map `f` (row `f° · ⊣ f ·`), the same entire/simple unit and counit. -/
theorem galois_map_comp {f : Rel α β} (hE : 𝟙 α ≤ f ∘r f°) (hS : f° ∘r f ≤ 𝟙 β) :
    GaloisConnection (α := Rel α γ) (β := Rel β γ) (f° ∘r ·) (f ∘r ·) := fun X Y =>
  ⟨fun h => calc X = 𝟙 α ∘r X := Relation.eq_comp.symm
      _ ≤ (f ∘r f°) ∘r X := comp_mono hE le_rfl
      _ = f ∘r (f° ∘r X) := Relation.comp_assoc
      _ ≤ f ∘r Y := comp_mono le_rfl h,
   fun h => calc f° ∘r X ≤ f° ∘r (f ∘r Y) := comp_mono le_rfl h
      _ = (f° ∘r f) ∘r Y := Relation.comp_assoc.symm
      _ ≤ 𝟙 β ∘r Y := comp_mono hS le_rfl
      _ = Y := Relation.eq_comp⟩

/-- `(·°) ⊣ (·°)` (row `° ⊣ °`): conversion is its own adjoint, an order isomorphism. -/
theorem galois_recip : GaloisConnection (α := Rel α β) (β := Rel β α) (·°) (·°) := fun _ _ =>
  ⟨fun h a b hR => h b a hR, fun h b a hR => h a b hR⟩

/-- `(R ∩ ·) ⊣ (R ⇒ ·)` (row `R∩ ⊣ R⇒`), Mathlib's Heyting adjunction of the Boolean algebra `Rel α β`. -/
theorem galois_inf_himp (R : Rel α β) : GaloisConnection (R ⊓ ·) (R ⇨ ·) := fun a c => by
  show R ⊓ a ≤ c ↔ a ≤ R ⇨ c
  rw [le_himp_iff, inf_comm]

theorem comp_union (R : Rel α β) (S T : Rel β γ) : R ∘r (S ⊔ T) = (R ∘r S) ⊔ (R ∘r T) := (galois_ldiv R).l_sup

theorem union_comp (R S : Rel α β) (T : Rel β γ) : (R ⊔ S) ∘r T = (R ∘r T) ⊔ (S ∘r T) := (galois_rdiv T).l_sup

theorem comp_zero (R : Rel α β) : R ∘r (⊥ : Rel β γ) = ⊥ := (galois_ldiv R).l_bot

theorem zero_comp (R : Rel β γ) : (⊥ : Rel α β) ∘r R = ⊥ := (galois_rdiv R).l_bot

/-- `R / S` preserves meets in `R`. -/
theorem rdiv_inter (R R' : Rel α γ) (S : Rel β γ) : rdiv (R ⊓ R') S = rdiv R S ⊓ rdiv R' S := (galois_rdiv S).u_inf

/-- `R \ S` preserves meets in `S`. -/
theorem ldiv_inter (R : Rel α β) (S S' : Rel α γ) : ldiv R (S ⊓ S') = ldiv R S ⊓ ldiv R S' := (galois_ldiv R).u_inf

/-- Right adjoints compose: `X / (S₁ S₂) = (X / S₂) / S₁`. -/
theorem rdiv_comp (X : Rel α δ) (S₁ : Rel β γ) (S₂ : Rel γ δ) : rdiv X (S₁ ∘r S₂) = rdiv (rdiv X S₂) S₁ := by
  exact (galois_rdiv (α := α) (S₁ ∘r S₂)).u_unique ((galois_rdiv S₁).compose (galois_rdiv S₂))
    fun _ => Relation.comp_assoc.symm

/-- `(S₁ S₂) \ X = S₂ \ (S₁ \ X)`. -/
theorem ldiv_comp (S₁ : Rel α β) (S₂ : Rel β γ) (X : Rel α δ) : ldiv (S₁ ∘r S₂) X = ldiv S₂ (ldiv S₁ X) := by
  exact (galois_ldiv (γ := δ) (S₁ ∘r S₂)).u_unique ((galois_ldiv S₂).compose (galois_ldiv S₁))
    fun _ => Relation.comp_assoc

/-- `R / S` turns joins in `S` into meets. -/
theorem rdiv_union (X : Rel α γ) (S S' : Rel β γ) : rdiv X (S ⊔ S') = rdiv X S ⊓ rdiv X S' :=
  (galois_div_anti X).l_sup

end Rel.Core.Rel

end
