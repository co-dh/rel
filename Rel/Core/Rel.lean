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

/-- `[inl, inr] = 𝟙`: the sum relator at identities. -/
theorem inl_inr_union : ((inl : Rel α (α ⊕ β))° ≫ inl) ⊔ ((inr : Rel β (α ⊕ β))° ≫ inr) = 𝟙 (α ⊕ β) :=
  ext fun x y => ⟨fun h => h.elim (fun ⟨_, hx, hy⟩ => hx.trans hy.symm) (fun ⟨_, hx, hy⟩ => hx.trans hy.symm),
    fun h => by subst h; cases x with | inl a => exact .inl ⟨a, rfl, rfl⟩ | inr b => exact .inr ⟨b, rfl, rfl⟩⟩

/-! ### The coproduct `[R,S]` and the product `⟨R,S⟩` -/

/-- `inl [R,S] = R`. -/
theorem inl_junc (R : Rel α γ) (S : Rel β γ) : inl ≫ junc R S = R :=
  ext fun a c => ⟨fun ⟨_, h, h'⟩ => by
      subst h; exact h'.elim (fun ⟨_, h, hR⟩ => Sum.inl.inj h ▸ hR) (fun ⟨_, h, _⟩ => nomatch h),
    fun h => ⟨_, rfl, .inl ⟨a, rfl, h⟩⟩⟩

/-- `inr [R,S] = S`. -/
theorem inr_junc (R : Rel α γ) (S : Rel β γ) : inr ≫ junc R S = S :=
  ext fun b c => ⟨fun ⟨_, h, h'⟩ => by
      subst h; exact h'.elim (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, h, hS⟩ => Sum.inr.inj h ▸ hS),
    fun h => ⟨_, rfl, .inr ⟨b, rfl, h⟩⟩⟩

/-- `[R,S] T = [R T, S T]`. -/
theorem junc_comp (R : Rel α γ) (S : Rel β γ) (T : Rel γ δ) : junc R S ≫ T = junc (R ≫ T) (S ≫ T) :=
  ext fun _ _ => ⟨fun ⟨c, h, hT⟩ => h.imp (fun ⟨a, h, hR⟩ => ⟨a, h, c, hR, hT⟩) (fun ⟨b, h, hS⟩ => ⟨b, h, c, hS, hT⟩),
    fun h => h.elim (fun ⟨a, h, c, hR, hT⟩ => ⟨c, .inl ⟨a, h, hR⟩, hT⟩) (fun ⟨b, h, c, hS, hT⟩ => ⟨c, .inr ⟨b, h, hS⟩, hT⟩)⟩

/-- `(R + S) [T,U] = [R T, S U]`, `R + S` the sum map `[R inl, S inr]`. -/
theorem sumMap_junc {ε : Type*} (R : Rel α γ) (S : Rel β δ) (T : Rel γ ε) (U : Rel δ ε) :
    junc (R ≫ inl) (S ≫ inr) ≫ junc T U = junc (R ≫ T) (S ≫ U) := by
  rw [junc_comp, Relation.comp_assoc, Relation.comp_assoc, inl_junc, inr_junc]

/-- `⟨R,S⟩ (T × U) = ⟨R T, S U⟩`, the dual of `sumMap_junc`; `inl_junc`'s dual `⟨R,S⟩ π₁ = R` needs `S` entire. -/
theorem rpair_rprodMap {ε : Type*} (R : Rel γ α) (S : Rel γ β) (T : Rel α δ) (U : Rel β ε) :
    rpair R S ≫ rprodMap T U = rpair (R ≫ T) (S ≫ U) :=
  ext fun _ _ => ⟨fun ⟨_, ⟨hR, hS⟩, hT, hU⟩ => ⟨⟨_, hR, hT⟩, _, hS, hU⟩,
    fun ⟨⟨b, hR, hT⟩, c, hS, hU⟩ => ⟨(b, c), ⟨hR, hS⟩, hT, hU⟩⟩

/-! ### The allegory axioms (Freyd §2.1) and the distributive laws (§2.21) in `Rel(Set)` -/

theorem recip_union (R S : Rel α β) : (R ⊔ S)° = R° ⊔ S° := ext fun _ _ => Iff.rfl

theorem junc_sumMap_recip (R : Rel α γ) (S : Rel β δ) :
    (junc (R ≫ inl) (S ≫ inr))° = junc (R° ≫ inl) (S° ≫ inr) := by
  unfold junc
  simp only [recip_union, Relation.flip_comp, flip_flip, Relation.comp_assoc]

theorem junc_recip (R : Rel α γ) (S : Rel β γ) :
    (junc R S)° = (R° ≫ inl) ⊔ (S° ≫ inr) := by
  unfold junc
  simp only [recip_union, Relation.flip_comp, flip_flip]

/-- The modular law: `R S ∩ T ⊑ (R ∩ T S°) S`. -/
theorem modular (R : Rel α β) (S : Rel β γ) (T : Rel α γ) : (R ≫ S) ⊓ T ≤ (R ⊓ (T ≫ S°)) ≫ S :=
  fun _ c ⟨⟨b, hR, hS⟩, hT⟩ => ⟨b, ⟨hR, c, hT, hS⟩, hS⟩

/-! ### The domain `𝓓 R = 𝟙 ∩ R R°` (Freyd §2.13)
  `𝓓 R ≤ 𝟙` and `𝓓 R ≤ R R°` are `inf_le_left`, `inf_le_right`; monotonicity is `galois_dom_top.monotone_l`. -/

-- notation, not a def: each law then states the body `Rel.Prog.dom` unfolds to, so it applies to `dom R` as it stands
local notation:max "𝓓" R:max => (𝟙 _ ⊓ R ≫ R°)

/-- `𝓓 (R S) ⊑ 𝓓 R` -/
theorem dom_comp_le (R : Rel α β) (S : Rel β γ) : 𝓓 (R ≫ S) ≤ 𝓓 R :=
  by rintro a _ ⟨rfl, _, ⟨b, h, _⟩, _⟩; exact ⟨rfl, b, h, h⟩

/-- `𝓓 R R = R` -/
theorem dom_comp_self (R : Rel α β) : 𝓓 R ≫ R = R :=
  ext fun a _ => ⟨fun ⟨_, ⟨e, _⟩, h⟩ => e ▸ h, fun h => ⟨a, ⟨rfl, _, h, h⟩, h⟩⟩

/-- Locality: `𝓓 (R 𝓓 S) = 𝓓 (R S)` -/
theorem dom_comp_dom (R : Rel α β) (S : Rel β γ) : 𝓓 (R ≫ 𝓓 S) = 𝓓 (R ≫ S) :=
  le_antisymm (by rintro a _ ⟨rfl, _, ⟨b, h, rfl, c, hc, _⟩, _⟩; exact ⟨rfl, c, ⟨b, h, hc⟩, b, h, hc⟩)
    (by rintro a _ ⟨rfl, c, ⟨b, h, hc⟩, _⟩; exact ⟨rfl, b, ⟨b, h, rfl, c, hc, hc⟩, b, h, rfl, c, hc, hc⟩)

/-- An `R` above `𝟙` is entire: `𝟙 ⊑ R ⟹ 𝓓 R = 𝟙` -/
theorem dom_eq_id_of_id_le {R : Rel α α} (h : 𝟙 α ≤ R) : 𝓓 R = 𝟙 α :=
  inf_of_le_left fun a _ e => e ▸ ⟨a, h a a rfl, h a a rfl⟩

/-! ### Monotonicity: `gcongr`'s rules for `;`, `⟨R,S⟩` and `°`, which Mathlib states only for `SetRel` -/

@[gcongr] theorem comp_mono {R R' : Rel α β} {S S' : Rel β γ} (hR : R ≤ R') (hS : S ≤ S') : R ≫ S ≤ R' ≫ S' :=
  fun _ _ ⟨b, h, h'⟩ => ⟨b, hR _ _ h, hS _ _ h'⟩

@[gcongr] theorem rpair_mono {R R' : Rel γ α} {S S' : Rel γ β} (hR : R ≤ R') (hS : S ≤ S') :
    rpair R S ≤ rpair R' S' := fun _ _ ⟨h, h'⟩ => ⟨hR _ _ h, hS _ _ h'⟩

@[gcongr] theorem recip_mono {R R' : Rel α β} (h : R ≤ R') : R° ≤ R'° := fun b a => h a b

@[gcongr] theorem junc_mono {R R' : Rel α γ} {S S' : Rel β γ} (hR : R ≤ R') (hS : S ≤ S') : junc R S ≤ junc R' S' :=
  sup_le_sup (comp_mono le_rfl hR) (comp_mono le_rfl hS)

/-- `[R ∪ R', S ∪ S'] = [R, S] ∪ [R', S']`: the coproduct of relations keeps joins. -/
theorem junc_sup (R R' : Rel α γ) (S S' : Rel β γ) : junc (R ⊔ R') (S ⊔ S') = junc R S ⊔ junc R' S' :=
  ext fun _ _ => ⟨fun h => h.elim (fun ⟨b, e, h⟩ => h.elim (fun r => .inl (.inl ⟨b, e, r⟩)) (fun r => .inr (.inl ⟨b, e, r⟩)))
      (fun ⟨b, e, h⟩ => h.elim (fun s => .inl (.inr ⟨b, e, s⟩)) (fun s => .inr (.inr ⟨b, e, s⟩))),
    fun h => h.elim (fun h => h.elim (fun ⟨b, e, r⟩ => .inl ⟨b, e, .inl r⟩) (fun ⟨b, e, s⟩ => .inr ⟨b, e, .inl s⟩))
      (fun h => h.elim (fun ⟨b, e, r⟩ => .inl ⟨b, e, .inr r⟩) (fun ⟨b, e, s⟩ => .inr ⟨b, e, .inr s⟩))⟩

/-- `R × (S ∪ S') = R × S ∪ R × S'`: the product of relations keeps joins in each factor. -/
theorem rprodMap_sup {δ : Type*} (R : Rel α γ) (S S' : Rel β δ) : rprodMap R (S ⊔ S') = rprodMap R S ⊔ rprodMap R S' :=
  ext fun _ _ => and_or_left

end Rel

end Rel.Core

end
