/-
  The concrete core (`doc/rel-repo-split-design.md` §2.1): a relation `Rel α β` is a predicate on pairs, with the
  allegory operators of `Rel(Set)` defined on it pointwise. No class: Rel proper is about this one model, and
  Imports only the toolchain.
-/
module

-- exposed: the bodies are the interface, unfolded by every importer
@[expose] public section

namespace Rel.Core

universe u v w x

/-- A relation from `α` to `β`. -/
def Rel (α : Type u) (β : Type v) : Type (max u v) := α → β → Prop

namespace Rel

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

/-! ### Operations -/

/-- The identity relation on `α`. -/
def id (α : Type u) : Rel α α := fun a b => a = b

/-- `R ≫ S`, diagram order: first `R`, then `S`. -/
def comp (R : Rel α β) (S : Rel β γ) : Rel α γ := fun a c => ∃ b, R a b ∧ S b c

/-- The converse `R°`. -/
def recip (R : Rel α β) : Rel β α := fun b a => R a b

def inter (R S : Rel α β) : Rel α β := fun a b => R a b ∧ S a b

def union (R S : Rel α β) : Rel α β := fun a b => R a b ∨ S a b

/-- `R − S`: the pairs of `R` not in `S` (the hom-lattices of `Rel(Set)` are Boolean). -/
def diff (R S : Rel α β) : Rel α β := fun a b => R a b ∧ ¬ S a b

def zero : Rel α β := fun _ _ => False

/-- The allegory order, as freyd states it (§2.11): `R ⊑ S` iff `R ∩ S = R`. -/
def le (R S : Rel α β) : Prop := inter R S = R

scoped infixr:80 " ≫ " => Rel.comp
scoped postfix:max "°" => Rel.recip
scoped infixl:70 " ∩ " => Rel.inter
scoped infixl:65 " ∪ " => Rel.union
scoped infix:50 " ⊑ " => Rel.le
scoped notation "𝟘" => Rel.zero
scoped notation:max "𝟙" α:max => Rel.id α

/-! ### Structure maps -/

/-- `⊤`, every pair. -/
def top : Rel α β := fun _ _ => True

/-- The graph `b = f(a)` of a function. -/
def graph (f : α → β) : Rel α β := fun a b => b = f a

/-- The coreflexive `{(a,a) ∣ P(a)}`. -/
def corefl (P : α → Prop) : Rel α α := fun a b => a = b ∧ P a

/-- `⟨R,S⟩`: `a` to `(b,c)` when `R a b` and `S a c`. -/
def rpair (R : Rel γ α) (S : Rel γ β) : Rel γ (α × β) := fun c p => R c p.1 ∧ S c p.2

/-- `R × S` on pairs. -/
def rprodMap (R : Rel α γ) (S : Rel β δ) : Rel (α × β) (γ × δ) := fun p q => R p.1 q.1 ∧ S p.2 q.2

/-- The first injection into `α ⊕ β`. -/
def inl : Rel α (α ⊕ β) := graph Sum.inl

/-- The second injection into `α ⊕ β`. -/
def inr : Rel β (α ⊕ β) := graph Sum.inr

/-- `[R,S] = inl° R ∪ inr° S` (B&dM 5.9). -/
def junc (R : Rel α γ) (S : Rel β γ) : Rel (α ⊕ β) γ := (inl° ≫ R) ∪ (inr° ≫ S)

/-! ### Unfolding lemmas -/

theorem ext {R S : Rel α β} (h : ∀ a b, R a b ↔ S a b) : R = S :=
  funext fun a => funext fun b => propext (h a b)

theorem le_iff {R S : Rel α β} : R ⊑ S ↔ ∀ a b, R a b → S a b :=
  ⟨fun h a b hR => (show (R ∩ S) a b from (congrFun (congrFun h a) b) ▸ hR).2,
   fun h => ext fun a b => ⟨And.left, fun hR => ⟨hR, h a b hR⟩⟩⟩

@[simp] theorem comp_apply (R : Rel α β) (S : Rel β γ) (a : α) (c : γ) : (R ≫ S) a c = ∃ b, R a b ∧ S b c := rfl

@[simp] theorem recip_apply (R : Rel α β) (b : β) (a : α) : R° b a = R a b := rfl

theorem graph_recip_graph (f : α → γ) (g : β → γ) (a : α) (b : β) : (graph f ≫ (graph g)°) a b ↔ f a = g b :=
  ⟨fun ⟨_, h, h'⟩ => h.symm.trans h', fun h => ⟨_, rfl, h⟩⟩

@[simp] theorem diff_apply (R S : Rel α β) (a : α) (b : β) : diff R S a b = (R a b ∧ ¬ S a b) := rfl

@[simp] theorem inter_apply (R S : Rel α β) (a : α) (b : β) : (R ∩ S) a b = (R a b ∧ S a b) := rfl

@[simp] theorem union_apply (R S : Rel α β) (a : α) (b : β) : (R ∪ S) a b = (R a b ∨ S a b) := rfl

/-! ### Laws -/

theorem comp_assoc (R : Rel α β) (S : Rel β γ) (T : Rel γ δ) : (R ≫ S) ≫ T = R ≫ (S ≫ T) :=
  ext fun _ _ => ⟨fun ⟨b, ⟨c, hR, hS⟩, hT⟩ => ⟨c, hR, b, hS, hT⟩, fun ⟨c, hR, b, hS, hT⟩ => ⟨b, ⟨c, hR, hS⟩, hT⟩⟩

theorem id_comp (R : Rel α β) : 𝟙 α ≫ R = R := ext fun _ _ => ⟨fun ⟨_, h, hR⟩ => h ▸ hR, fun hR => ⟨_, rfl, hR⟩⟩

theorem comp_id (R : Rel α β) : R ≫ 𝟙 β = R := ext fun _ _ => ⟨fun ⟨_, hR, h⟩ => h ▸ hR, fun hR => ⟨_, hR, rfl⟩⟩

/-- `⟨π₁, π₂⟩ = 𝟙`: the product relator at identities. -/
theorem rpair_fst_snd : rpair (graph Prod.fst) (graph Prod.snd) = 𝟙 (α × β) :=
  ext fun _ _ => ⟨fun ⟨h1, h2⟩ => (Prod.ext h1 h2).symm, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- `[inl, inr] = 𝟙`: the sum relator at identities. -/
theorem inl_inr_union : ((inl : Rel α (α ⊕ β))° ≫ inl) ∪ ((inr : Rel β (α ⊕ β))° ≫ inr) = 𝟙 (α ⊕ β) :=
  ext fun x y => ⟨fun h => h.elim (fun ⟨_, hx, hy⟩ => hx.trans hy.symm) (fun ⟨_, hx, hy⟩ => hx.trans hy.symm),
    fun h => by subst h; cases x with | inl a => exact .inl ⟨a, rfl, rfl⟩ | inr b => exact .inr ⟨b, rfl, rfl⟩⟩

theorem inter_idem (R : Rel α β) : R ∩ R = R := ext fun _ _ => ⟨And.left, fun h => ⟨h, h⟩⟩

theorem union_idem (R : Rel α β) : R ∪ R = R := ext fun _ _ => ⟨fun h => h.elim (fun h => h) (fun h => h), Or.inl⟩

theorem le_refl (R : Rel α β) : R ⊑ R := inter_idem R

theorem le_antisymm {R S : Rel α β} (h₁ : R ⊑ S) (h₂ : S ⊑ R) : R = S :=
  ext fun a b => ⟨le_iff.1 h₁ a b, le_iff.1 h₂ a b⟩

theorem le_trans {R S T : Rel α β} (h₁ : R ⊑ S) (h₂ : S ⊑ T) : R ⊑ T :=
  le_iff.2 fun a b h => le_iff.1 h₂ a b (le_iff.1 h₁ a b h)

/-! ### The allegory axioms (Freyd §2.1) and the distributive laws (§2.21) in `Rel(Set)` -/

theorem recip_recip (R : Rel α β) : R°° = R := rfl

theorem recip_comp (R : Rel α β) (S : Rel β γ) : (R ≫ S)° = S° ≫ R° :=
  ext fun _ _ => ⟨fun ⟨b, h, h'⟩ => ⟨b, h', h⟩, fun ⟨b, h, h'⟩ => ⟨b, h', h⟩⟩

theorem recip_union (R S : Rel α β) : (R ∪ S)° = R° ∪ S° := ext fun _ _ => Iff.rfl

theorem inter_le_left (R S : Rel α β) : R ∩ S ⊑ R := le_iff.2 fun _ _ h => h.1

theorem inter_le_right (R S : Rel α β) : R ∩ S ⊑ S := le_iff.2 fun _ _ h => h.2

theorem le_inter {R S T : Rel α β} (h₁ : T ⊑ R) (h₂ : T ⊑ S) : T ⊑ R ∩ S :=
  le_iff.2 fun a b h => ⟨le_iff.1 h₁ a b h, le_iff.1 h₂ a b h⟩

theorem le_union_left (R S : Rel α β) : R ⊑ R ∪ S := le_iff.2 fun _ _ => Or.inl

theorem le_union_right (R S : Rel α β) : S ⊑ R ∪ S := le_iff.2 fun _ _ => Or.inr

theorem union_le {R S T : Rel α β} (h₁ : R ⊑ T) (h₂ : S ⊑ T) : R ∪ S ⊑ T :=
  le_iff.2 fun a b h => h.elim (le_iff.1 h₁ a b) (le_iff.1 h₂ a b)

theorem zero_le (R : Rel α β) : 𝟘 ⊑ R := le_iff.2 fun _ _ h => h.elim

theorem inter_union (R S T : Rel α β) : R ∩ (S ∪ T) = (R ∩ S) ∪ (R ∩ T) :=
  ext fun _ _ => ⟨fun ⟨h, h'⟩ => h'.imp (⟨h, ·⟩) (⟨h, ·⟩),
    fun h => h.elim (fun ⟨h, h'⟩ => ⟨h, Or.inl h'⟩) (fun ⟨h, h'⟩ => ⟨h, Or.inr h'⟩)⟩

theorem comp_union (R : Rel α β) (S T : Rel β γ) : R ≫ (S ∪ T) = (R ≫ S) ∪ (R ≫ T) :=
  ext fun _ _ => ⟨fun ⟨b, h, h'⟩ => h'.imp (fun h' => ⟨b, h, h'⟩) (fun h' => ⟨b, h, h'⟩),
    fun h => h.elim (fun ⟨b, h, h'⟩ => ⟨b, h, Or.inl h'⟩) (fun ⟨b, h, h'⟩ => ⟨b, h, Or.inr h'⟩)⟩

theorem union_comp (R S : Rel α β) (T : Rel β γ) : (R ∪ S) ≫ T = (R ≫ T) ∪ (S ≫ T) :=
  ext fun _ _ => ⟨fun ⟨b, h, h'⟩ => h.imp (fun h => ⟨b, h, h'⟩) (fun h => ⟨b, h, h'⟩),
    fun h => h.elim (fun ⟨b, h, h'⟩ => ⟨b, Or.inl h, h'⟩) (fun ⟨b, h, h'⟩ => ⟨b, Or.inr h, h'⟩)⟩

theorem comp_zero (R : Rel α β) : R ≫ (𝟘 : Rel β γ) = 𝟘 := ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h, False.elim⟩

theorem zero_comp (R : Rel β γ) : (𝟘 : Rel α β) ≫ R = 𝟘 := ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h, False.elim⟩

/-- The modular law: `R S ∩ T ⊑ (R ∩ T S°) S`. -/
theorem modular (R : Rel α β) (S : Rel β γ) (T : Rel α γ) : (R ≫ S) ∩ T ⊑ (R ∩ (T ≫ S°)) ≫ S :=
  le_iff.2 fun _ c ⟨⟨b, hR, hS⟩, hT⟩ => ⟨b, ⟨hR, c, hT, hS⟩, hS⟩

end Rel

end Rel.Core

end
