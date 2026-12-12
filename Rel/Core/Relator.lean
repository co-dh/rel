/-
  Relators (B&dM 5.1) on the concrete core (`doc/rel-architecture.zh.typ` §8.4 step 2, P5 = L): a type constructor `F`
  with an action `map` on relations that keeps identity, composition, order and converse. `×`, `+`, the constant
  `F(X) = C`, the identity and the composite of two relators are instances; the instances for `PF`, list and the rest
  live in `Rel/Lang/Laws/Relator.lean`, where `Classical` is allowed. Axioms stay within `{propext, Quot.sound}`.
-/
module

public import Rel.Core.Rel
public import Mathlib.Data.Sum.Basic

-- exposed: the bodies are the interface, unfolded by every importer
@[expose] public section

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Core

open scoped Rel.Core.Rel

/-- `R × S` on pairs is functorial in both arguments. -/
theorem Rel.rprodMap_id (α β : Type) : Rel.rprodMap (@Eq α) (@Eq β) = @Eq (α × β) :=
  Rel.ext fun _ _ => ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem Rel.rprodMap_comp {α β γ α' β' γ' : Type} (R : Rel α β) (S : Rel β γ) (R' : Rel α' β') (S' : Rel β' γ') :
    Rel.rprodMap R R' ∘r Rel.rprodMap S S' = Rel.rprodMap (R ∘r S) (R' ∘r S') :=
  Rel.ext fun _ _ => ⟨fun ⟨r, ⟨h1, h2⟩, h3, h4⟩ => ⟨⟨r.1, h1, h3⟩, ⟨r.2, h2, h4⟩⟩,
    fun ⟨⟨b, h1, h3⟩, ⟨b', h2, h4⟩⟩ => ⟨(b, b'), ⟨h1, h2⟩, h3, h4⟩⟩

@[gcongr] theorem Rel.rprodMap_mono{α β γ δ : Type} {R R' : Rel α β} {S S' : Rel γ δ} (h : R ≤ R') (h' : S ≤ S') :
    Rel.rprodMap R S ≤ Rel.rprodMap R' S' :=
  fun _ _ ⟨a, b⟩ => ⟨h _ _ a, h' _ _ b⟩

theorem Rel.rprodMap_recip {α β γ δ : Type} (R : Rel α β) (S : Rel γ δ) :
    (Rel.rprodMap R S)° = Rel.rprodMap R° S° := rfl

/-- `R × S` written as the pair `⟨π₁R, π₂S⟩`, as a product relator elaborates: its converse is `⟨π₁R°, π₂S°⟩`. -/
theorem Rel.rpair_proj_recip {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    (Rel.rpair (Rel.graph Prod.fst ∘r R) (Rel.graph Prod.snd ∘r S))° =
      Rel.rpair (Rel.graph Prod.fst ∘r R°) (Rel.graph Prod.snd ∘r S°) :=
  Rel.ext fun _ _ => ⟨fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨⟨_, rfl, h1 ▸ r⟩, _, rfl, h2 ▸ s⟩,
    fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨⟨_, rfl, h1 ▸ r⟩, _, rfl, h2 ▸ s⟩⟩

/-- `rpair_proj_recip` at a side already read as `𝟙` (`π₁ 𝟙` is `π₁`; a simp drops it before `°` meets the pair):
    `(𝟙×S)°` is `𝟙×S°`. -/
theorem Rel.rpair_fst_recip {α β δ : Type} (S : Rel β δ) :
    (Rel.rpair (Rel.graph (Prod.fst : α × β → α)) (Rel.graph Prod.snd ∘r S))° =
      Rel.rpair (Rel.graph Prod.fst) (Rel.graph Prod.snd ∘r S°) := by
  simpa [Relation.comp_eq, show ((@Eq α)° : Rel α α) = Eq from funext fun _ => funext fun _ => propext eq_comm]
    using Rel.rpair_proj_recip (@Eq α) S

/-- `(R×𝟙)°` is `R°×𝟙`, as `rpair_fst_recip`. -/
theorem Rel.rpair_snd_recip {α β γ : Type} (R : Rel α γ) :
    (Rel.rpair (Rel.graph Prod.fst ∘r R) (Rel.graph (Prod.snd : α × β → β)))° =
      Rel.rpair (Rel.graph Prod.fst ∘r R°) (Rel.graph Prod.snd) := by
  simpa [Relation.comp_eq, show ((@Eq β)° : Rel β β) = Eq from funext fun _ => funext fun _ => propext eq_comm]
    using Rel.rpair_proj_recip R (@Eq β)

/-- `⟨π₁R, π₂S⟩ = R×S`: the product relator as a program names it, not as it elaborates (`Embed.foldSet`). -/
theorem Rel.rpair_comp_eq_rprodMap {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    Rel.rpair (Rel.graph Prod.fst ∘r R) (Rel.graph Prod.snd ∘r S) = Rel.rprodMap R S :=
  Rel.ext fun _ _ => ⟨fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨h1 ▸ r, h2 ▸ s⟩, fun ⟨r, s⟩ => ⟨⟨_, rfl, r⟩, _, rfl, s⟩⟩

/-- `⟨π₁, π₂S⟩ = 𝟙×S`: `rpair_comp_eq_rprodMap` at a side already read as `𝟙` (`π₁ 𝟙` is `π₁`). -/
theorem Rel.rpair_fst_eq_rprodMap {α β δ : Type} (S : Rel β δ) :
    Rel.rpair (Rel.graph (Prod.fst : α × β → α)) (Rel.graph Prod.snd ∘r S) = Rel.rprodMap (@Eq α) S :=
  Rel.ext fun _ _ => ⟨fun ⟨h1, _, h2, s⟩ => ⟨h1.symm, h2 ▸ s⟩, fun ⟨h1, s⟩ => ⟨h1.symm, _, rfl, s⟩⟩

/-- `⟨π₁R, π₂⟩ = R×𝟙`, as `rpair_fst_eq_rprodMap`. -/
theorem Rel.rpair_snd_eq_rprodMap {α β γ : Type} (R : Rel α γ) :
    Rel.rpair (Rel.graph Prod.fst ∘r R) (Rel.graph (Prod.snd : α × β → β)) = Rel.rprodMap R (@Eq β) :=
  Rel.ext fun _ _ => ⟨fun ⟨⟨_, h1, r⟩, h2⟩ => ⟨h1 ▸ r, h2.symm⟩, fun ⟨r, h2⟩ => ⟨⟨_, rfl, r⟩, h2.symm⟩⟩

/-- `R + S` on sums is Mathlib's `Sum.LiftRel R S`. -/
theorem Rel.liftRel_id (α β : Type) : Sum.LiftRel (@Eq α) (@Eq β) = @Eq (α ⊕ β) :=
  Rel.ext fun x y => by
    cases x <;> cases y
    · exact ⟨fun h => congrArg Sum.inl (Sum.liftRel_inl_inl.1 h), fun h => Sum.liftRel_inl_inl.2 (Sum.inl.inj h)⟩
    · exact ⟨fun h => (Sum.not_liftRel_inl_inr h).elim, fun h => nomatch h⟩
    · exact ⟨fun h => (Sum.not_liftRel_inr_inl h).elim, fun h => nomatch h⟩
    · exact ⟨fun h => congrArg Sum.inr (Sum.liftRel_inr_inr.1 h), fun h => Sum.liftRel_inr_inr.2 (Sum.inr.inj h)⟩

theorem Rel.liftRel_comp {α β γ α' β' γ' : Type} (R : Rel α β) (S : Rel β γ) (R' : Rel α' β') (S' : Rel β' γ') :
    Sum.LiftRel R R' ∘r Sum.LiftRel S S' = Sum.LiftRel (R ∘r S) (R' ∘r S') :=
  Rel.ext fun x z => by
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

theorem Rel.liftRel_recip {α β γ δ : Type} (R : Rel α β) (S : Rel γ δ) :
    (Sum.LiftRel R S)° = Sum.LiftRel R° S° :=
  Rel.ext fun y x => by
    cases x <;> cases y
    · exact (Sum.liftRel_inl_inl (r := R) (s := S)).trans (Sum.liftRel_inl_inl (r := R°) (s := S°)).symm
    · exact ⟨fun h => (Sum.not_liftRel_inl_inr (r := R) (s := S) h).elim,
        fun h => (Sum.not_liftRel_inr_inl (r := R°) (s := S°) h).elim⟩
    · exact ⟨fun h => (Sum.not_liftRel_inr_inl (r := R) (s := S) h).elim,
        fun h => (Sum.not_liftRel_inl_inr (r := R°) (s := S°) h).elim⟩
    · exact (Sum.liftRel_inr_inr (r := R) (s := S)).trans (Sum.liftRel_inr_inr (r := R°) (s := S°)).symm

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
  map_comp : ∀ {α β γ : O} (R : Rel (El α) (El β)) (S : Rel (El β) (El γ)), map R ∘r map S = map (R ∘r S)
  map_recip : ∀ {α β : O} (R : Rel (El α) (El β)), map R° = (map R)°

namespace Relator

/-- `F(X) = X`. -/
def idR : Relator where
  F X := X
  map R := R
  map_id _ := rfl
  map_comp _ _ := rfl
  map_mono h := h
  map_recip _ := rfl

/-- `F(X) = C`, `F(R) = 𝟙`. -/
def const (C : Type) : Relator where
  F _ := C
  map _ := @Eq C
  map_id _ := rfl
  map_comp _ _ := Relation.eq_comp
  map_mono _ := _root_.le_refl _
  map_recip _ := Rel.ext fun _ _ => eq_comm

/-- `(G ∘ F)(X) = G(F(X))`: each law of the composite is the same law of `F`, then of `G`. -/
def comp (G F : Relator) : Relator where
  F X := G.F (F.F X)
  map R := G.map (F.map R)
  map_id α := by rw [F.map_id, G.map_id]
  map_comp R S := by rw [G.map_comp, F.map_comp]
  map_mono h := G.map_mono (F.map_mono h)
  map_recip R := by rw [F.map_recip, G.map_recip]

/-- `(F × G)(X) = F(X) × G(X)`, `(F × G)(R) = F(R) × G(R)`. -/
def prod (F G : Relator) : Relator where
  F X := F.F X × G.F X
  map R := Rel.rprodMap (F.map R) (G.map R)
  map_id α := by rw [F.map_id, G.map_id, Rel.rprodMap_id]
  map_comp R S := by rw [Rel.rprodMap_comp, F.map_comp, G.map_comp]
  map_mono h := Rel.rprodMap_mono (F.map_mono h) (G.map_mono h)
  map_recip R := by rw [F.map_recip, G.map_recip, Rel.rprodMap_recip]

/-- `(F + G)(X) = F(X) ⊕ G(X)`, `(F + G)(R) = [F(R) inl, G(R) inr]`. -/
def sum (F G : Relator) : Relator where
  F X := F.F X ⊕ G.F X
  map R := Sum.LiftRel (F.map R) (G.map R)
  map_id α := by rw [F.map_id, G.map_id, Rel.liftRel_id]
  map_comp R S := by rw [Rel.liftRel_comp, F.map_comp, G.map_comp]
  map_mono h := fun _ _ => Sum.LiftRel.mono (fun a b => F.map_mono h a b) (fun a b => G.map_mono h a b)
  map_recip R := by rw [F.map_recip, G.map_recip, Rel.liftRel_recip]

end Relator

end Rel.Core
