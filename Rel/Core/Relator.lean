/-
  Relators (B&dM 5.1) on the concrete core (`doc/rel-architecture.zh.typ` §8.4 step 2, P5 = L): a type constructor `F`
  with an action `map` on relations that keeps identity, composition, order and converse. `×`, `+`, the constant
  `F(X) = C`, the identity and the composite of two relators are instances; the instances for `PF`, list and the rest
  live in `Rel/Lang/Laws/Relator.lean`, where `Classical` is allowed. Axioms stay within `{propext, Quot.sound}`.
-/
module

public import Rel.Core.Rel

-- exposed: the bodies are the interface, unfolded by every importer
@[expose] public section

namespace Rel.Core

open scoped Rel.Core.Rel

/-- `R × S` on pairs is functorial in both arguments. -/
theorem Rel.rprodMap_id (α β : Type) : Rel.rprodMap (Rel.id α) (Rel.id β) = Rel.id (α × β) :=
  Rel.ext fun _ _ => ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

theorem Rel.rprodMap_comp {α β γ α' β' γ' : Type} (R : Rel α β) (S : Rel β γ) (R' : Rel α' β') (S' : Rel β' γ') :
    Rel.rprodMap R R' ≫ Rel.rprodMap S S' = Rel.rprodMap (R ≫ S) (R' ≫ S') :=
  Rel.ext fun _ _ => ⟨fun ⟨r, ⟨h1, h2⟩, h3, h4⟩ => ⟨⟨r.1, h1, h3⟩, ⟨r.2, h2, h4⟩⟩,
    fun ⟨⟨b, h1, h3⟩, ⟨b', h2, h4⟩⟩ => ⟨(b, b'), ⟨h1, h2⟩, h3, h4⟩⟩

theorem Rel.rprodMap_mono {α β γ δ : Type} {R R' : Rel α β} {S S' : Rel γ δ} (h : R ⊑ R') (h' : S ⊑ S') :
    Rel.rprodMap R S ⊑ Rel.rprodMap R' S' :=
  Rel.le_iff.2 fun _ _ ⟨a, b⟩ => ⟨Rel.le_iff.1 h _ _ a, Rel.le_iff.1 h' _ _ b⟩

theorem Rel.rprodMap_recip {α β γ δ : Type} (R : Rel α β) (S : Rel γ δ) :
    (Rel.rprodMap R S)° = Rel.rprodMap R° S° := rfl

/-- `R × S` written as the pair `⟨π₁R, π₂S⟩`, as a product relator elaborates: its converse is `⟨π₁R°, π₂S°⟩`. -/
theorem Rel.rpair_proj_recip {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) :
    (Rel.rpair (Rel.graph Prod.fst ≫ R) (Rel.graph Prod.snd ≫ S))° =
      Rel.rpair (Rel.graph Prod.fst ≫ R°) (Rel.graph Prod.snd ≫ S°) :=
  Rel.ext fun _ _ => ⟨fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨⟨_, rfl, h1 ▸ r⟩, _, rfl, h2 ▸ s⟩,
    fun ⟨⟨_, h1, r⟩, _, h2, s⟩ => ⟨⟨_, rfl, h1 ▸ r⟩, _, rfl, h2 ▸ s⟩⟩

/-- `R + S` on sums: `[R inl, S inr]`. -/
def Rel.sumMap {α β γ δ : Type} (R : Rel α γ) (S : Rel β δ) : Rel (α ⊕ β) (γ ⊕ δ) :=
  Rel.junc (R ≫ Rel.inl) (S ≫ Rel.inr)

section sumMap
variable {α β γ δ : Type} {R : Rel α γ} {S : Rel β δ}

theorem Rel.sumMap_inl_inl {a : α} {c : γ} : Rel.sumMap R S (.inl a) (.inl c) ↔ R a c :=
  ⟨fun h => h.elim (fun ⟨_, h, _, hR, hy⟩ => by cases h; cases hy; exact hR)
      (fun ⟨_, h, _, _, hy⟩ => by cases h),
   fun h => Or.inl ⟨a, rfl, c, h, rfl⟩⟩

theorem Rel.sumMap_inr_inr {b : β} {d : δ} : Rel.sumMap R S (.inr b) (.inr d) ↔ S b d :=
  ⟨fun h => h.elim (fun ⟨_, h, _, _, hy⟩ => by cases h)
      (fun ⟨_, h, _, hS, hy⟩ => by cases h; cases hy; exact hS),
   fun h => Or.inr ⟨b, rfl, d, h, rfl⟩⟩

theorem Rel.sumMap_inl_inr {a : α} {d : δ} : ¬ Rel.sumMap R S (.inl a) (.inr d) :=
  fun h => h.elim (fun ⟨_, _, _, _, hy⟩ => by cases hy) (fun ⟨_, h, _⟩ => by cases h)

theorem Rel.sumMap_inr_inl {b : β} {c : γ} : ¬ Rel.sumMap R S (.inr b) (.inl c) :=
  fun h => h.elim (fun ⟨_, h, _⟩ => by cases h) (fun ⟨_, _, _, _, hy⟩ => by cases hy)

end sumMap

theorem Rel.sumMap_id (α β : Type) : Rel.sumMap (Rel.id α) (Rel.id β) = Rel.id (α ⊕ β) :=
  Rel.ext fun x y => by
    cases x <;> cases y
    · exact ⟨fun h => congrArg Sum.inl (Rel.sumMap_inl_inl.1 h), fun h => Rel.sumMap_inl_inl.2 (Sum.inl.inj h)⟩
    · exact ⟨fun h => (Rel.sumMap_inl_inr h).elim, fun h => nomatch h⟩
    · exact ⟨fun h => (Rel.sumMap_inr_inl h).elim, fun h => nomatch h⟩
    · exact ⟨fun h => congrArg Sum.inr (Rel.sumMap_inr_inr.1 h), fun h => Rel.sumMap_inr_inr.2 (Sum.inr.inj h)⟩

theorem Rel.sumMap_comp {α β γ α' β' γ' : Type} (R : Rel α β) (S : Rel β γ) (R' : Rel α' β') (S' : Rel β' γ') :
    Rel.sumMap R R' ≫ Rel.sumMap S S' = Rel.sumMap (R ≫ S) (R' ≫ S') :=
  Rel.ext fun x z => by
    cases x <;> cases z
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => ?_⟩
      · cases y with
        | inl b => exact Rel.sumMap_inl_inl.2 ⟨b, Rel.sumMap_inl_inl.1 h1, Rel.sumMap_inl_inl.1 h2⟩
        | inr b => exact (Rel.sumMap_inl_inr h1).elim
      · obtain ⟨b, h1, h2⟩ := Rel.sumMap_inl_inl.1 h
        exact ⟨.inl b, Rel.sumMap_inl_inl.2 h1, Rel.sumMap_inl_inl.2 h2⟩
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => (Rel.sumMap_inl_inr h).elim⟩
      cases y with
      | inl b => exact (Rel.sumMap_inl_inr h2).elim
      | inr b => exact (Rel.sumMap_inl_inr h1).elim
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => (Rel.sumMap_inr_inl h).elim⟩
      cases y with
      | inl b => exact (Rel.sumMap_inr_inl h1).elim
      | inr b => exact (Rel.sumMap_inr_inl h2).elim
    · refine ⟨fun ⟨y, h1, h2⟩ => ?_, fun h => ?_⟩
      · cases y with
        | inl b => exact (Rel.sumMap_inr_inl h1).elim
        | inr b => exact Rel.sumMap_inr_inr.2 ⟨b, Rel.sumMap_inr_inr.1 h1, Rel.sumMap_inr_inr.1 h2⟩
      · obtain ⟨b, h1, h2⟩ := Rel.sumMap_inr_inr.1 h
        exact ⟨.inr b, Rel.sumMap_inr_inr.2 h1, Rel.sumMap_inr_inr.2 h2⟩

theorem Rel.sumMap_mono {α β γ δ : Type} {R R' : Rel α β} {S S' : Rel γ δ} (h : R ⊑ R') (h' : S ⊑ S') :
    Rel.sumMap R S ⊑ Rel.sumMap R' S' :=
  Rel.le_iff.2 fun x y hxy => by
    cases x <;> cases y
    · exact Rel.sumMap_inl_inl.2 (Rel.le_iff.1 h _ _ (Rel.sumMap_inl_inl.1 hxy))
    · exact (Rel.sumMap_inl_inr hxy).elim
    · exact (Rel.sumMap_inr_inl hxy).elim
    · exact Rel.sumMap_inr_inr.2 (Rel.le_iff.1 h' _ _ (Rel.sumMap_inr_inr.1 hxy))

theorem Rel.sumMap_recip {α β γ δ : Type} (R : Rel α β) (S : Rel γ δ) :
    (Rel.sumMap R S)° = Rel.sumMap R° S° :=
  Rel.ext fun y x => by
    cases x <;> cases y
    · exact (Rel.sumMap_inl_inl (R := R) (S := S)).trans (Rel.sumMap_inl_inl (R := R°) (S := S°)).symm
    · exact ⟨fun h => (Rel.sumMap_inl_inr (R := R) (S := S) h).elim,
        fun h => (Rel.sumMap_inr_inl (R := R°) (S := S°) h).elim⟩
    · exact ⟨fun h => (Rel.sumMap_inr_inl (R := R) (S := S) h).elim,
        fun h => (Rel.sumMap_inl_inr (R := R°) (S := S°) h).elim⟩
    · exact (Rel.sumMap_inr_inr (R := R) (S := S)).trans (Rel.sumMap_inr_inr (R := R°) (S := S°)).symm

/-! ### Relators -/

/-- What the hylo laws read of a relator: an object map with a monotone action on relations. The power relator `E`
    (`F(R)` totality-dependent, converse law false) has this much but is not a `Relator`; `Relator` extends it, so its
    projection `Relator.toMonoRelator` is the one way a relator is used as one. -/
structure MonoRelator where
  F : Type → Type
  map : {α β : Type} → Rel α β → Rel (F α) (F β)
  map_mono : ∀ {α β : Type} {R S : Rel α β}, R ⊑ S → map R ⊑ map S

/-- A relator (B&dM 5.1): an object map `F` with an action `map` on relations, `F(𝟙) = 𝟙`, `F(R)F(S) = F(RS)`,
    `R ⊑ S ⟹ F(R) ⊑ F(S)` and `F(R°) = F(R)°`. -/
structure Relator extends MonoRelator where
  map_id : ∀ α, map (Rel.id α) = Rel.id (F α)
  map_comp : ∀ {α β γ : Type} (R : Rel α β) (S : Rel β γ), map R ≫ map S = map (R ≫ S)
  map_recip : ∀ {α β : Type} (R : Rel α β), map R° = (map R)°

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
  map _ := Rel.id C
  map_id _ := rfl
  map_comp _ _ := Rel.id_comp _
  map_mono _ := Rel.le_refl _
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
  map R := Rel.sumMap (F.map R) (G.map R)
  map_id α := by rw [F.map_id, G.map_id, Rel.sumMap_id]
  map_comp R S := by rw [Rel.sumMap_comp, F.map_comp, G.map_comp]
  map_mono h := Rel.sumMap_mono (F.map_mono h) (G.map_mono h)
  map_recip R := by rw [F.map_recip, G.map_recip, Rel.sumMap_recip]

end Relator

end Rel.Core
