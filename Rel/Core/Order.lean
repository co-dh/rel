/-
  Galois connections on explicit orders. `Galois le₁ le₂ l u` is the adjunction `l ⊣ u` between two preorders given
  as relations, not as a class: the dual and the contravariant case are the same law with a flipped relation
  (`Galois.dual`), and instances state their order as `⊑`. Imports only the toolchain.
-/
module

-- exposed: the bodies are the interface, unfolded by every importer
@[expose] public section

namespace Rel.Core

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- `l ⊣ u`: `l x ≤ y ↔ x ≤ u y`. -/
def Galois (le₁ : α → α → Prop) (le₂ : β → β → Prop) (l : α → β) (u : β → α) : Prop :=
  ∀ x y, le₂ (l x) y ↔ le₁ x (u y)

/-- `j` is a least upper bound of `x` and `x'`; the greatest lower bound is `IsLub (flip le)`. -/
def IsLub (le : α → α → Prop) (j x x' : α) : Prop := ∀ z, le j z ↔ le x z ∧ le x' z

/-- `j` is least; the greatest element is `IsLeast (flip le)`. -/
def IsLeast (le : α → α → Prop) (j : α) : Prop := ∀ z, le j z

theorem IsLub.unique {le : α → α → Prop} (rf : ∀ a, le a a) (as : ∀ a b, le a b → le b a → a = b) {j j' x x' : α}
    (h : IsLub le j x x') (h' : IsLub le j' x x') : j = j' :=
  as _ _ ((h j').2 ((h' j').1 (rf _))) ((h' j).2 ((h j).1 (rf _)))

theorem IsLeast.unique {le : α → α → Prop} (as : ∀ a b, le a b → le b a → a = b) {j j' : α} (h : IsLeast le j)
    (h' : IsLeast le j') : j = j' :=
  as _ _ (h j') (h' j)

namespace Galois

variable {le₁ : α → α → Prop} {le₂ : β → β → Prop} {l : α → β} {u : β → α} (g : Galois le₁ le₂ l u)
include g

theorem counit (r₁ : ∀ a, le₁ a a) (y : β) : le₂ (l (u y)) y := (g _ _).2 (r₁ _)

theorem unit (r₂ : ∀ b, le₂ b b) (x : α) : le₁ x (u (l x)) := (g _ _).1 (r₂ _)

theorem l_mono (r₂ : ∀ b, le₂ b b) (t₁ : ∀ {a b c}, le₁ a b → le₁ b c → le₁ a c) {x x' : α} (h : le₁ x x') :
    le₂ (l x) (l x') :=
  (g _ _).2 (t₁ h (g.unit r₂ _))

theorem u_mono (r₁ : ∀ a, le₁ a a) (t₂ : ∀ {a b c}, le₂ a b → le₂ b c → le₂ a c) {y y' : β} (h : le₂ y y') :
    le₁ (u y) (u y') :=
  (g _ _).1 (t₂ (g.counit r₁ _) h)

/-- `l` preserves joins. -/
theorem l_lub {j x x' : α} (h : IsLub le₁ j x x') : IsLub le₂ (l j) (l x) (l x') := fun z =>
  (g j z).trans ((h _).trans (and_congr (g x z).symm (g x' z).symm))

/-- `l` preserves the least element. -/
theorem l_least {j : α} (h : IsLeast le₁ j) : IsLeast le₂ (l j) := fun z => (g j z).2 (h _)

/-- `u ⊣ l` on the flipped orders: `u` preserves meets by `l_lub`, and so on. -/
theorem dual : Galois (flip le₂) (flip le₁) u l := fun y x => (g x y).symm

/-- `l'∘l ⊣ u∘u'`. -/
theorem comp {le₃ : γ → γ → Prop} {l' : β → γ} {u' : γ → β} (g' : Galois le₂ le₃ l' u') :
    Galois le₁ le₃ (l' ∘ l) (u ∘ u') := fun x z => (g' _ _).trans (g _ _)

/-- A right adjoint is unique up to the antisymmetry of `le₁`. -/
theorem u_unique (r₁ : ∀ a, le₁ a a) (as : ∀ a b, le₁ a b → le₁ b a → a = b) {u' : β → α}
    (g' : Galois le₁ le₂ l u') : u = u' :=
  funext fun y => as _ _ ((g' _ _).1 (g.counit r₁ y)) ((g _ _).1 (g'.counit r₁ y))

end Galois

end Rel.Core

end
