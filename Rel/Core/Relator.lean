/-
  Relators (B&dM 5.1) on the concrete core (`doc/rel-architecture.zh.typ` §8.4 step 2, P5 = L): a type constructor `F`
  with an action `map` on relations that keeps identity, composition, order and converse. the constant `F(X) = C`, the
  identity and the composite of two relators are instances, and `×`, `+` of the two-argument `BiRelator`; the list relator is `listRelator`; the instances for `PF`
  and the rest live in `Rel/Lang/Laws/Relator.lean`, where `Classical` is allowed. Axioms stay within `{propext, Quot.sound}`.
-/
module

public import Rel.Core.Rel
public import Mathlib.Data.Sum.Basic
public import Mathlib.Data.List.Forall2
public import Rel.Core.StepAttr

-- exposed: the bodies are the interface, unfolded by every importer
@[expose] public section

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Core

open scoped Rel.Core.Rel

/-- `R × S` written as the pair `⟨π₁R, π₂S⟩`, as a product relator elaborates: its converse is `⟨π₁R°, π₂S°⟩`. -/
theorem Rel.rpair_proj_recip {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    (Rel.rpair (Rel.graph Prod.fst ≫ R) (Rel.graph Prod.snd ≫ S))° =
      Rel.rpair (Rel.graph Prod.fst ≫ R°) (Rel.graph Prod.snd ≫ S°) :=
  Rel.ext fun _ _ => ⟨fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨⟨_, rfl, h1 ▸ r⟩, _, rfl, h2 ▸ s⟩,
    fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨⟨_, rfl, h1 ▸ r⟩, _, rfl, h2 ▸ s⟩⟩

/-- `rpair_proj_recip` at a side already read as `𝟙` (`π₁ 𝟙` is `π₁`; a simp drops it before `°` meets the pair):
    `(𝟙×S)°` is `𝟙×S°`. -/
theorem Rel.rpair_fst_recip {α β δ : Type} (S : Rel β δ) :
    (Rel.rpair (Rel.graph (Prod.fst : α × β → α)) (Rel.graph Prod.snd ≫ S))° =
      Rel.rpair (Rel.graph Prod.fst) (Rel.graph Prod.snd ≫ S°) := by
  simpa [Relation.comp_eq, show ((@Eq α)° : Rel α α) = Eq from funext fun _ => funext fun _ => propext eq_comm]
    using Rel.rpair_proj_recip (@Eq α) S

/-- `(R×𝟙)°` is `R°×𝟙`, as `rpair_fst_recip`. -/
theorem Rel.rpair_snd_recip {α β γ : Type} (R : Rel α γ) :
    (Rel.rpair (Rel.graph Prod.fst ≫ R) (Rel.graph (Prod.snd : α × β → β)))° =
      Rel.rpair (Rel.graph Prod.fst ≫ R°) (Rel.graph Prod.snd) := by
  simpa [Relation.comp_eq, show ((@Eq β)° : Rel β β) = Eq from funext fun _ => funext fun _ => propext eq_comm]
    using Rel.rpair_proj_recip R (@Eq β)

/-- `⟨π₁R, π₂S⟩ = R×S`: the product relator as a program names it, not as it elaborates (`Embed.foldSet`). -/
@[relator_fold] theorem Rel.rpair_comp_eq_rprodMap {α β γ δ : Type*} (R : Rel α γ) (S : Rel β δ) :
    Rel.rpair (Rel.graph Prod.fst ≫ R) (Rel.graph Prod.snd ≫ S) = Rel.rprodMap R S :=
  Rel.ext fun _ _ => ⟨fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨h1 ▸ r, h2 ▸ s⟩, fun ⟨r, s⟩ => ⟨⟨_, rfl, r⟩, _, rfl, s⟩⟩

/-- `⟨π₁, π₂S⟩ = 𝟙×S`: `rpair_comp_eq_rprodMap` at a side already read as `𝟙` (`π₁ 𝟙` is `π₁`). -/
@[relator_fold] theorem Rel.rpair_fst_eq_rprodMap {α β δ : Type} (S : Rel β δ) :
    Rel.rpair (Rel.graph (Prod.fst : α × β → α)) (Rel.graph Prod.snd ≫ S) = Rel.rprodMap (@Eq α) S :=
  Rel.ext fun _ _ => ⟨fun ⟨h1, _, h2, s⟩ => ⟨h1.symm, h2 ▸ s⟩, fun ⟨h1, s⟩ => ⟨h1.symm, _, rfl, s⟩⟩

/-- `⟨π₁R, π₂⟩ = R×𝟙`, as `rpair_fst_eq_rprodMap`. -/
@[relator_fold] theorem Rel.rpair_snd_eq_rprodMap {α β γ : Type} (R : Rel α γ) :
    Rel.rpair (Rel.graph Prod.fst ≫ R) (Rel.graph (Prod.snd : α × β → β)) = Rel.rprodMap R (@Eq β) :=
  Rel.ext fun _ _ => ⟨fun ⟨⟨_, h1, r⟩, h2⟩ => ⟨h1 ▸ r, h2.symm⟩, fun ⟨r, h2⟩ => ⟨⟨_, rfl, r⟩, h2.symm⟩⟩

/-- `[R inl, S inr]`, the sum map as a program spells it (`Rel.Prog.sumRelator`), is `Sum.LiftRel R S`. -/
@[relator_fold] theorem Rel.junc_inl_inr_eq_liftRel {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    Rel.junc (R ≫ Rel.inl) (S ≫ Rel.inr) = Sum.LiftRel R S :=
  Rel.ext fun x y => by cases x <;> cases y <;> simp [Rel.junc, Rel.inl, Rel.inr, Rel.graph]

/-- `inl (R + S) = R inl`: the sum map on the left summand (B&dM 2.6). -/
theorem Rel.inl_liftRel {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    (Rel.inl : Rel α (α ⊕ β)) ≫ Sum.LiftRel R S = R ≫ Rel.inl :=
  Rel.junc_inl_inr_eq_liftRel R S ▸ Rel.ext fun x y => by
    cases y <;> simp [Rel.junc, Rel.inl, Rel.inr, Rel.graph, Relation.Comp]

/-- `inr (R + S) = S inr`: the sum map on the right summand (B&dM 2.6). -/
theorem Rel.inr_liftRel {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    (Rel.inr : Rel β (α ⊕ β)) ≫ Sum.LiftRel R S = S ≫ Rel.inr :=
  Rel.junc_inl_inr_eq_liftRel R S ▸ Rel.ext fun x y => by
    cases y <;> simp [Rel.junc, Rel.inl, Rel.inr, Rel.graph, Relation.Comp]

/-- `inl° R inl ∪ inr° S inr = R+S`: `junc_inl_inr_eq_liftRel` with `junc` unfolded, as a program's `⊕` elaborates and
    `rel_fin` reads it, so both spellings normalise to `Sum.LiftRel`. -/
theorem Rel.inl_inr_union_eq_liftRel {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    ((Rel.inl : Rel α (α ⊕ β))° ≫ (R ≫ Rel.inl)) ⊔ ((Rel.inr : Rel β (α ⊕ β))° ≫ (S ≫ Rel.inr)) = Sum.LiftRel R S :=
  Rel.junc_inl_inr_eq_liftRel R S

/-! ### Relators -/

universe u

/-- What the hylo laws read of a relator: an object map with a monotone action on relations. The power relator `E`
    (`F(R)` totality-dependent, converse law false) has this much but is not a `Relator`; `Relator` extends it, so its
    projection `Relator.toMonoRelator` is the one way a relator is used as one. The objects are any `O` read as types by
    `El` (`Obj` with `Obj.El` for the power relator, whose `P(A)` depends on `A`, not only on `A.El`); left out, `El`
    is the identity on `Type`, the type-constructor relators of B&dM. -/
structure MonoRelator {O : Type u} (El : O → Type := by exact fun x => x) where
  F : O → O
  map : {α β : O} → Rel (El α) (El β) → Rel (El (F α)) (El (F β))
  map_mono : ∀ {α β : O} {R S : Rel (El α) (El β)}, R ≤ S → map R ≤ map S

attribute [gcongr] MonoRelator.map_mono

/-- A relator (B&dM 5.1): an object map `F` with an action `map` on relations, `F(𝟙) = 𝟙`, `F(R)F(S) = F(RS)`,
    `R ≤ S ⟹ F(R) ≤ F(S)` and `F(R°) = F(R)°`; over objects `O` read by `El` as `MonoRelator`. -/
structure Relator {O : Type u} (El : O → Type := by exact fun x => x) extends MonoRelator El where
  map_id : ∀ α, map (@Eq (El α)) = @Eq (El (F α))
  map_comp : ∀ {α β γ : O} (R : Rel (El α) (El β)) (S : Rel (El β) (El γ)), map R ≫ map S = map (R ≫ S)
  map_recip : ∀ {α β : O} (R : Rel (El α) (El β)), map R° = (map R)°

namespace Relator

/-- `F(X) = X`. -/
def idR {O : Type u} {El : O → Type} : Relator El where
  F X := X
  map R := R
  map_id _ := rfl
  map_comp _ _ := rfl
  map_mono h := h
  map_recip _ := rfl

/-- `F(X) = C`, `F(R) = 𝟙`. -/
def const {O : Type u} {El : O → Type} (C : O) : Relator El where
  F _ := C
  map _ := @Eq (El C)
  map_id _ := rfl
  map_comp _ _ := Relation.eq_comp
  map_mono _ := _root_.le_refl _
  map_recip _ := Rel.ext fun _ _ => eq_comm

/-- `(G ∘ F)(X) = G(F(X))`: each law of the composite is the same law of `F`, then of `G`. -/
def comp {O : Type u} {El : O → Type} (G F : Relator El) : Relator El where
  F X := G.F (F.F X)
  map R := G.map (F.map R)
  map_id α := by rw [F.map_id, G.map_id]
  map_comp R S := by rw [G.map_comp, F.map_comp]
  map_mono h := G.map_mono (F.map_mono h)
  map_recip R := by rw [F.map_recip, G.map_recip]

/-- A **natural transformation** `n : F → G` between relators (B&dM 2.7, strict): a component `n X` per object, natural
    in every relation, `F(S) n = n G(S)`; one structure, so a natural transformation is passed whole, never as `n`, `hn`. -/
structure NatTrans {O : Type u} {El : O → Type} (F G : Relator El) where
  app : ∀ X : O, Rel (El (F.F X)) (El (G.F X))
  naturality : ∀ {X Y : O} (S : Rel (El X) (El Y)), F.map S ≫ app Y = app X ≫ G.map S

end Relator

/-- A relator of two arguments (B&dM 5.1 for a bifunctor): an object map `F` of two objects with an action `map` on two
    relations that keeps identity, composition, order and converse in both at once; over objects `O` read by `El` as
    `Relator`. `×` (`BiRelator.prod`) and `+` (`BiRelator.sum`) are its instances. -/
structure BiRelator {O : Type u} (El : O → Type := by exact fun x => x) where
  F : O → O → O
  map : {α β γ δ : O} → Rel (El α) (El β) → Rel (El γ) (El δ) → Rel (El (F α γ)) (El (F β δ))
  map_mono : ∀ {α β γ δ : O} {R R' : Rel (El α) (El β)} {S S' : Rel (El γ) (El δ)}, R ≤ R' → S ≤ S' →
    map R S ≤ map R' S'
  map_id : ∀ α γ, map (@Eq (El α)) (@Eq (El γ)) = @Eq (El (F α γ))
  map_comp : ∀ {α β γ α' β' γ' : O} (R : Rel (El α) (El β)) (S : Rel (El β) (El γ)) (R' : Rel (El α') (El β'))
    (S' : Rel (El β') (El γ')), map R R' ≫ map S S' = map (R ≫ S) (R' ≫ S')
  map_recip : ∀ {α β γ δ : O} (R : Rel (El α) (El β)) (S : Rel (El γ) (El δ)), map R° S° = (map R S)°

attribute [gcongr] BiRelator.map_mono

namespace BiRelator

-- reducible, so `rw`/`simp` with a field meet a goal written in `Rel.rprodMap` or `Sum.LiftRel` itself
/-- `R × S` on pairs, `Rel.rprodMap`. -/
@[relator] abbrev prod : BiRelator where
  F := Prod
  map := Rel.rprodMap
  map_mono h h' := fun _ _ ⟨a, b⟩ => ⟨h _ _ a, h' _ _ b⟩
  map_id _ _ := Rel.ext fun _ _ => ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  map_comp _ _ _ _ := Rel.ext fun _ _ => ⟨fun ⟨r, ⟨h1, h2⟩, h3, h4⟩ => ⟨⟨r.1, h1, h3⟩, ⟨r.2, h2, h4⟩⟩,
    fun ⟨⟨b, h1, h3⟩, ⟨b', h2, h4⟩⟩ => ⟨(b, b'), ⟨h1, h2⟩, h3, h4⟩⟩
  map_recip _ _ := rfl

/-- `R + S` on sums, Mathlib's `Sum.LiftRel R S`. -/
@[relator] abbrev sum : BiRelator where
  F := Sum
  map := Sum.LiftRel
  map_mono h h' := fun _ _ => Sum.LiftRel.mono h h'
  map_id _ _ := Rel.ext fun x y => by
    cases x <;> cases y
    · exact ⟨fun h => congrArg Sum.inl (Sum.liftRel_inl_inl.1 h), fun h => Sum.liftRel_inl_inl.2 (Sum.inl.inj h)⟩
    · exact ⟨fun h => (Sum.not_liftRel_inl_inr h).elim, fun h => nomatch h⟩
    · exact ⟨fun h => (Sum.not_liftRel_inr_inl h).elim, fun h => nomatch h⟩
    · exact ⟨fun h => congrArg Sum.inr (Sum.liftRel_inr_inr.1 h), fun h => Sum.liftRel_inr_inr.2 (Sum.inr.inj h)⟩
  map_comp _ _ _ _ := Rel.ext fun x z => by
    cases x <;> cases z
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => ?_⟩
      · cases y with
        | inl b => exact Sum.liftRel_inl_inl.2 ⟨b, Sum.liftRel_inl_inl.1 h1, Sum.liftRel_inl_inl.1 h2⟩
        | inr b => exact (Sum.not_liftRel_inl_inr h1).elim
      · obtain ⟨b, h1, h2⟩ := Sum.liftRel_inl_inl.1 h
        exact ⟨.inl b, Sum.liftRel_inl_inl.2 h1, Sum.liftRel_inl_inl.2 h2⟩
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => (Sum.not_liftRel_inl_inr h).elim⟩
      cases y with
      | inl b => exact (Sum.not_liftRel_inl_inr h2).elim
      | inr b => exact (Sum.not_liftRel_inl_inr h1).elim
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => (Sum.not_liftRel_inr_inl h).elim⟩
      cases y with
      | inl b => exact (Sum.not_liftRel_inr_inl h1).elim
      | inr b => exact (Sum.not_liftRel_inr_inl h2).elim
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => ?_⟩
      · cases y with
        | inl b => exact (Sum.not_liftRel_inr_inl h1).elim
        | inr b => exact Sum.liftRel_inr_inr.2 ⟨b, Sum.liftRel_inr_inr.1 h1, Sum.liftRel_inr_inr.1 h2⟩
      · obtain ⟨b, h1, h2⟩ := Sum.liftRel_inr_inr.1 h
        exact ⟨.inr b, Sum.liftRel_inr_inr.2 h1, Sum.liftRel_inr_inr.2 h2⟩
  map_recip R S := Eq.symm <| Rel.ext fun y x => by
    cases x <;> cases y
    · exact (Sum.liftRel_inl_inl (r := R) (s := S)).trans (Sum.liftRel_inl_inl (r := R°) (s := S°)).symm
    · exact ⟨fun h => (Sum.not_liftRel_inl_inr (r := R) (s := S) h).elim,
        fun h => (Sum.not_liftRel_inr_inl (r := R°) (s := S°) h).elim⟩
    · exact ⟨fun h => (Sum.not_liftRel_inr_inl (r := R) (s := S) h).elim,
        fun h => (Sum.not_liftRel_inl_inr (r := R°) (s := S°) h).elim⟩
    · exact (Sum.liftRel_inr_inr (r := R) (s := S)).trans (Sum.liftRel_inr_inr (r := R°) (s := S°)).symm

variable {O : Type u} {El : O → Type}

/-- `B ∘ ⟨F, G⟩`: `X ↦ B(F(X), G(X))`, `R ↦ B(F(R), G(R))`; each law is `F`'s and `G`'s, then `B`'s
    (`F × G` is `prod.comp F G`, `F + G` is `sum.comp F G`). -/
def comp (B : BiRelator El) (F G : Relator El) : Relator El where
  F X := B.F (F.F X) (G.F X)
  map R := B.map (F.map R) (G.map R)
  map_id α := by rw [F.map_id, G.map_id, B.map_id]
  map_comp R S := by rw [B.map_comp, F.map_comp, G.map_comp]
  map_mono h := B.map_mono (F.map_mono h) (G.map_mono h)
  map_recip R := by rw [F.map_recip, G.map_recip, B.map_recip]

end BiRelator

/-- `𝟙 × 𝟙 = 𝟙`, `BiRelator.prod.map_id` at the `rprodMap` spelling `rel_norm` reaches: with `rpair_fst_snd` it ends
    the four `⟨π₁R, π₂S⟩` cases, so `⟨π₁, π₂⟩` and `𝟙 × 𝟙` both normalise to `𝟙`. -/
theorem Rel.rprodMap_id {α β : Type} : Rel.rprodMap (@Eq α) (@Eq β) = @Eq (α × β) := BiRelator.prod.map_id α β

/-- The list relator (B&dM 5.1): `F(R)` is `List.Forall₂ R`, equal length and related elementwise; the laws are proved
    on `List.Forall₂` directly, because a relator ranges over every `Type` (`Rel.Lang.mapDen_eq_listRelator` ties it
    to the term's `mapDen`). Not reducible: simp would unfold `listRelator.map` to `List.Forall₂`, and a generated
    `d.rel` (`Embed.genRel`) would then no longer read as the relator's map. -/
def listRelator : Relator where
  F := List
  map R := List.Forall₂ R
  map_id α := Rel.ext fun xs ys => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h with
      | nil => rfl
      | cons h _ ih => exact h ▸ ih ▸ rfl
    · subst h; induction xs with
      | nil => exact .nil
      | cons x xs ih => exact .cons rfl ih
  map_comp R S := Rel.ext fun xs zs => by
    refine ⟨fun ⟨ys, h1, h2⟩ => ?_, fun h => ?_⟩
    · have comp {xs : List _} {ys : List _} (h1 : List.Forall₂ R xs ys) :
          ∀ {zs : List _}, List.Forall₂ S ys zs → List.Forall₂ (fun a c => ∃ b, R a b ∧ S b c) xs zs := by
        induction h1 with
        | nil => intro zs h2; cases h2; exact .nil
        | cons hr _ ih => intro zs h2; cases h2 with | cons hs ht => exact .cons ⟨_, hr, hs⟩ (ih ht)
      exact comp h1 h2
    · induction h with
      | nil => exact ⟨[], .nil, .nil⟩
      | cons hr _ ih =>
        obtain ⟨b, hr, hs⟩ := hr
        obtain ⟨ys, h1, h2⟩ := ih
        exact ⟨b :: ys, .cons hr h1, .cons hs h2⟩
  map_mono h := fun _ _ hx => by
    induction hx with
    | nil => exact .nil
    | cons hr _ ih => exact .cons (h _ _ hr) ih
  map_recip R := Rel.ext fun ys xs => ⟨fun h => List.Forall₂.flip h, fun h => List.Forall₂.flip h⟩

-- `gcongr` unifies at reducible transparency, where `listRelator.F α` (not reducible, above) would not meet a `List α`
-- (`Sorting.sort`'s codomain, a `d.rel`'s `(Obj.arr A).El`); the hint lets the relator's `map_mono` key the goal without unfolding `listRelator`
unif_hint (α : Type) where
  ⊢ listRelator.F α =?= List α

end Rel.Core
