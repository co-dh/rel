/-
  The concrete core (`doc/rel-repo-split-design.md` §2.1): a relation is Mathlib's `Rel α β`, a predicate on pairs,
  with the allegory operators of `Rel(Set)` as abbreviations of Mathlib's lattice, `Relation.Comp` and `flip`.
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Tactic.GCongr.Core

-- exposed: the bodies are the interface, unfolded by every importer
@[expose] public section

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Core

universe u v w x

namespace Rel

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

/-! ### Operations -/


-- `R ≫ S`: first `R` then `S`, the `.rel` spelling of `Relation.Comp`; not `CategoryStruct.comp`, so Mathlib's
-- `Relation` lemmas (`comp_assoc`, `comp_eq`) apply with no unfolding.
scoped infixr:80 " ≫ " => Relation.Comp
scoped postfix:max "°" => flip
scoped notation:max "𝟙" α:max => @Eq α

/-! ### Structure maps -/

/-- The graph `b = f(a)` of a function. -/
def graph (f : α → β) : Rel α β := fun a b => b = f a

/-- The coreflexive `{(a,a) ∣ P(a)}`. -/
def corefl (P : α → Prop) : Rel α α := fun a b => a = b ∧ P a

/-- `⟨R,S⟩`: `a` to `(b,c)` when `R a b` and `S a c`. -/
def rpair (R : Rel γ α) (S : Rel γ β) : Rel γ (α × β) := fun c p => R c p.1 ∧ S c p.2

-- protected: `Rel.Prog.π₁` is the Obj-typed shell over it, and both namespaces are opened together; reducible, so a
-- `graph` lemma still matches it
/-- `π₁ : α × β ⟶ α`, the first projection, tabulating `⊤` with `π₂` (`isProduct`). -/
@[reducible] protected def π₁ : Rel (α × β) α := graph Prod.fst

/-- `π₂ : α × β ⟶ β`, the second projection. -/
@[reducible] protected def π₂ : Rel (α × β) β := graph Prod.snd

/-- `cat : [α] × [α] ⟶ [α]`, concatenation `(xs, ys) ↦ xs ++ ys` (B&dM p.129 ⧺); reducible as `π₁`, and protected:
    `Rel.Prog.Row.cat` is the Obj-typed shell over it. -/
@[reducible] protected def cat : Rel (List α × List α) (List α) := graph fun p => p.1 ++ p.2

/-- `R × S` on pairs. -/
def rprodMap (R : Rel α γ) (S : Rel β δ) : Rel (α × β) (γ × δ) := fun p q => R p.1 q.1 ∧ S p.2 q.2

/-- The first injection into `α ⊕ β`. -/
def inl : Rel α (α ⊕ β) := graph Sum.inl

/-- The second injection into `α ⊕ β`. -/
def inr : Rel β (α ⊕ β) := graph Sum.inr

/-- `[R,S] = inl° R ∪ inr° S` (B&dM 5.9). -/
def junc (R : Rel α γ) (S : Rel β γ) : Rel (α ⊕ β) γ := (inl° ≫ R) ⊔ (inr° ≫ S)

/-! ### Unfolding lemmas -/

theorem ext {R S : Rel α β} (h : ∀ a b, R a b ↔ S a b) : R = S :=
  funext fun a => funext fun b => propext (h a b)

@[simp] theorem comp_apply (R : Rel α β) (S : Rel β γ) (a : α) (c : γ) : (R ≫ S) a c = ∃ b, R a b ∧ S b c := rfl

@[simp] theorem recip_apply (R : Rel α β) (b : β) (a : α) : R° b a = R a b := rfl

theorem graph_recip_graph (f : α → γ) (g : β → γ) (a : α) (b : β) : (graph f ≫ (graph g)°) a b ↔ f a = g b :=
  ⟨fun ⟨_, h, h'⟩ => h.symm.trans h', fun h => ⟨_, rfl, h⟩⟩

@[simp] theorem diff_apply (R S : Rel α β) (a : α) (b : β) : sdiff R S a b = (R a b ∧ ¬ S a b) := rfl

@[simp] theorem inter_apply (R S : Rel α β) (a : α) (b : β) : (R ⊓ S) a b = (R a b ∧ S a b) := rfl

@[simp] theorem union_apply (R S : Rel α β) (a : α) (b : β) : (R ⊔ S) a b = (R a b ∨ S a b) := rfl

/-! ### Laws -/

/-- `⟨π₁, π₂⟩ = 𝟙`: the product relator at identities. -/
theorem rpair_fst_snd : rpair (graph Prod.fst) (graph Prod.snd) = 𝟙 (α × β) :=
  ext fun _ _ => ⟨fun ⟨h1, h2⟩ => (Prod.ext h1 h2).symm, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- `⟨X,Y⟩ = Xπ₁° ∩ Yπ₂°` (B&dM 4.3, the allegory's pairing): the graph bridge of `rpair`; `Proj.meet` reads the
    converse `(P×Q)° = P°×Q°` through it, and `Allegory.meet_recip_comp_eq_dom` computes `⟨𝟙,R⟩π₁` from it. -/
theorem rpair_eq_meet_proj (X : Rel γ α) (Y : Rel γ β) :
    (X ≫ (graph Prod.fst : Rel (α × β) α)° ⊓ Y ≫ (graph Prod.snd : Rel (α × β) β)°) = rpair X Y :=
  ext fun _ _ => ⟨fun ⟨⟨_, ha, ea⟩, ⟨_, hb, eb⟩⟩ => ⟨ea ▸ ha, eb ▸ hb⟩, fun ⟨ha, hb⟩ => ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩⟩⟩

/-- `[inl, inr] = 𝟙`: the sum relator at identities. -/
theorem inl_inr_union : ((inl : Rel α (α ⊕ β))° ≫ inl) ⊔ ((inr : Rel β (α ⊕ β))° ≫ inr) = 𝟙 (α ⊕ β) :=
  ext fun x y => ⟨fun h => h.elim (fun ⟨_, hx, hy⟩ => hx.trans hy.symm) (fun ⟨_, hx, hy⟩ => hx.trans hy.symm),
    fun h => by subst h; cases x with | inl a => exact .inl ⟨a, rfl, rfl⟩ | inr b => exact .inr ⟨b, rfl, rfl⟩⟩

/-! ### The coproduct `[R,S]` and the product `⟨R,S⟩` -/

/-! ### The allegory axioms (Freyd §2.1) and the distributive laws (§2.21) in `Rel(Set)` -/

/-- The modular law: `R S ∩ T ⊑ (R ∩ T S°) S`. -/
theorem modular (R : Rel α β) (S : Rel β γ) (T : Rel α γ) : (R ≫ S) ⊓ T ≤ (R ⊓ (T ≫ S°)) ≫ S :=
  fun _ c ⟨⟨b, hR, hS⟩, hT⟩ => ⟨b, ⟨hR, c, hT, hS⟩, hS⟩

/-! ### Monotonicity: `gcongr`'s rules for `;`, `⟨R,S⟩`, `R × S` and `°`, which Mathlib states only for `SetRel` -/

@[gcongr] theorem comp_mono {R R' : Rel α β} {S S' : Rel β γ} (hR : R ≤ R') (hS : S ≤ S') : R ≫ S ≤ R' ≫ S' :=
  fun _ _ ⟨b, h, h'⟩ => ⟨b, hR _ _ h, hS _ _ h'⟩

@[gcongr] theorem rpair_mono {R R' : Rel γ α} {S S' : Rel γ β} (hR : R ≤ R') (hS : S ≤ S') :
    rpair R S ≤ rpair R' S' :=
  calc rpair R S ≤ R ≫ (graph Prod.fst : Rel (α × β) α)° ⊓ S ≫ (graph Prod.snd : Rel (α × β) β)° :=
        ge_of_eq (rpair_eq_meet_proj R S)
    _ ≤ R' ≫ (graph Prod.fst : Rel (α × β) α)° ⊓ S' ≫ (graph Prod.snd : Rel (α × β) β)° :=
        inf_le_inf (comp_mono hR le_rfl) (comp_mono hS le_rfl)
    _ = rpair R' S' := rpair_eq_meet_proj R' S'

@[gcongr] theorem rprodMap_mono {R R' : Rel α γ} {S S' : Rel β δ} (hR : R ≤ R') (hS : S ≤ S') :
    rprodMap R S ≤ rprodMap R' S' := fun _ _ ⟨h, h'⟩ => ⟨hR _ _ h, hS _ _ h'⟩

@[gcongr] theorem recip_mono {R R' : Rel α β} (h : R ≤ R') : R° ≤ R'° := fun b a => h a b

/-- `R × (S ∪ S') = R × S ∪ R × S'`: the product of relations keeps joins in each factor. -/
theorem rprodMap_sup {δ : Type*} (R : Rel α γ) (S S' : Rel β δ) : rprodMap R (S ⊔ S') = rprodMap R S ⊔ rprodMap R S' :=
  ext fun _ _ => and_or_left

end Rel

end Rel.Core

end
