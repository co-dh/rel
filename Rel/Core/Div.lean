/-
  Division on the concrete core (Freyd §2.31, §2.312): `R / S` is right division and `R \ S` left division.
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

-- the one spelling of the divisions on `Rel`, as `.rel` and the design doc write them (the `pointfree` gate refuses the
-- name); `\` outranks Mathlib's `SDiff` `\` in scope, where set difference is written `sdiff`
scoped infixl:70 " / " => rdiv

/-- Left division `R \ S = (S° / R°)°`: the largest `X` with `R ≫ X ≤ S` (`le_ldiv_iff`). -/
def ldiv (R : Rel α β) (S : Rel α γ) : Rel β γ := (S° / R°)°

@[inherit_doc ldiv] scoped infix:70 (priority := high) " \\ " => ldiv

@[simp] theorem rdiv_apply (R : Rel α γ) (S : Rel β γ) (a : α) (b : β) : (R / S) a b = ∀ c, S b c → R a c := rfl

@[simp] theorem ldiv_apply (R : Rel α β) (S : Rel α γ) (b : β) (c : γ) : (R \ S) b c = ∀ a, R a b → S a c := rfl

/-- `(· ≫ S) ⊣ (· / S)` (Freyd §2.31). -/
theorem galois_rdiv (S : Rel β γ) : GaloisConnection (α := Rel α β) (· ≫ S) (· / S) := fun _ _ =>
  ⟨fun h a b hX c hS => h a c ⟨b, hX, hS⟩, fun h a c ⟨b, hX, hS⟩ => h a b hX c hS⟩

/-- `(R ≫ ·) ⊣ (R \ ·)` (Freyd §2.312). -/
theorem galois_ldiv (R : Rel α β) : GaloisConnection (α := Rel β γ) (R ≫ ·) (R \ ·) := fun _ _ =>
  ⟨fun h b c hX a hR => h a c ⟨b, hR, hX⟩, fun h a c ⟨b, hR, hX⟩ => h b c hX a hR⟩

/-- `(·°) ⊣ (·°)` (row `° ⊣ °`): conversion is its own adjoint, an order isomorphism. -/
theorem galois_recip : GaloisConnection (α := Rel α β) (β := Rel β α) (·°) (·°) := fun _ _ =>
  ⟨fun h a b hR => h b a hR, fun h b a hR => h a b hR⟩

/-- `R / S` preserves meets in `R`. -/
theorem rdiv_inter (R R' : Rel α γ) (S : Rel β γ) : (R ⊓ R') / S = R / S ⊓ R' / S := (galois_rdiv S).u_inf

/-- `R \ S` preserves meets in `S`. -/
theorem ldiv_inter (R : Rel α β) (S S' : Rel α γ) : R \ (S ⊓ S') = R \ S ⊓ R \ S' := (galois_ldiv R).u_inf

end Rel.Core.Rel

end
