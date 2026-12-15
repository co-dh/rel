module

public import Rel.Core.Relator
public import Rel.Core.Fix

@[expose] public section

/-! # Hylomorphisms `μX. c F(X) h` and the initial algebra of a relator (B&dM 6.1–6.2, architecture §8.4 step 4)

The set model's facts are `hyloUP` (the one solution of `X = c F(X) h` when `c ∋ᶠ` is well-founded and `F(R)` is local
at `∋ᶠ`) and `hyloInd` (induction on `μ`); both read points, as `Rel.modular` does for the allegory. An
`InitialAlgebra` states the fold's universal property (B&dM 6.1) as its field; `InitialAlgebra.ofWf` proves it from
`hyloUP` for the set model, and the laws of the fold (cancellation, reflection, fusion) are calcs over that field. -/

namespace Rel.Core
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

section Hylo
variable {A B : Type} (M : MonoRelator) (c : _root_.Rel A (M.F A)) (h : _root_.Rel (M.F B) B)

/-- One unfolding `c F(X) h` of the hylomorphism `μX. c F(X) h`. -/
def hyloStep (X : _root_.Rel A B) : _root_.Rel A B := c ≫ M.map X ≫ h

theorem hyloStep_mono : Monotone (hyloStep M c h) := fun _ _ hXY => comp_mono le_rfl (comp_mono (M.map_mono hXY) le_rfl)

theorem hyloStep_mu : hyloStep M c h (mu (hyloStep M c h)) = mu (hyloStep M c h) := mu_fix (hyloStep_mono M c h)

/-- **`hyloUP`** (B&dM 2.10 for `c = α°`; set-model analogue of Theorem 6.3, p.149): if `c ∋ᶠ` is well-founded (`Acc` at every point) and `F(R)` at `s` reads `R`
    only at the points `s ∋ᶠ`, then `X = c F(X) h` has the one solution `μX. c F(X) h`. `⟸` is `mu_fix`; `⟹` is
    induction on `Acc`: at `a` the solution `X` agrees with `μ` on every `x` below `a`, so locality swaps them in `F`. -/
theorem hyloUP (mem : ∀ T, _root_.Rel (M.F T) T)
    (loc : ∀ {X Y : Type} (R S : _root_.Rel X Y) (s : M.F X), (∀ x, mem X s x → ∀ y, R x y ↔ S x y) →
      ∀ t, M.map R s t ↔ M.map S s t)
    (wf : ∀ a, Acc (fun x a => ∃ s, c a s ∧ mem A s x) a) (X : _root_.Rel A B) :
    X = hyloStep M c h X ↔ X = mu (hyloStep M c h) := by
  refine ⟨fun hX => ?_, fun hX => hX ▸ (hyloStep_mu M c h).symm⟩
  funext a b
  refine propext ?_
  induction wf a generalizing b with
  | intro a _ ih =>
    refine (Iff.of_eq (congrFun (congrFun hX a) b)).trans (Iff.trans ?_ (Iff.of_eq (congrFun (congrFun (hyloStep_mu M c h) a) b)))
    exact ⟨fun ⟨s, hs, t, ht, hh⟩ => ⟨s, hs, t, (loc _ _ s (fun x hx y => ih x ⟨s, hs, hx⟩ y) t).1 ht, hh⟩,
      fun ⟨s, hs, t, ht, hh⟩ => ⟨s, hs, t, (loc _ _ s (fun x hx y => ih x ⟨s, hs, hx⟩ y) t).2 ht, hh⟩⟩

/-- **`hyloInd`** (set-model analogue of Theorem 6.3's induction, p.149): induction on `μX. c F(X) h`. `P` holds at `a` once it holds, with the value in `μ`, at every point
    `F` reaches from `c a`; only monotonicity of `F(R)` is used (no well-foundedness, so cycles are allowed). -/
theorem hyloInd (P : A → B → Prop)
    (hP : ∀ a s t b, c a s → M.map (fun a b => mu (hyloStep M c h) a b ∧ P a b) s t → h t b → P a b)
    {a : A} {b : B} (hv : mu (hyloStep M c h) a b) : P a b :=
  have hY : hyloStep M c h (fun a b => mu (hyloStep M c h) a b ∧ P a b) ≤ fun a b => mu (hyloStep M c h) a b ∧ P a b :=
    fun a b ⟨s, hs, t, ht, hh⟩ =>
      ⟨(Iff.of_eq (congrFun (congrFun (hyloStep_mu M c h) a) b)).1
        ⟨s, hs, t, (M.map_mono (fun _ _ h => h.1)) _ _ ht, hh⟩, hP a s t b hs ht hh⟩
  ((mu_le hY) a b hv).2

end Hylo

section HyloFusion
variable {A B B' : Type} (M : Relator) (c : _root_.Rel A (M.F A))

/-- **`hyloLax`** (lax fusion, B&dM p.260): `F(T) h ≤ h' T ⟹ μX. c F(X) h ≤ (μX. c F(X) h') T`, for `T : B' → B`. The right
    side is a prefixed point of `X ↦ c F(X) h`: `c F(μ' T) h = c F(μ') F(T) h ≤ c F(μ') h' T = μ' T`. -/
theorem hyloLax (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B' B) (hT : M.map T ≫ h ≤ h' ≫ T) :
    mu (hyloStep M.toMonoRelator c h) ≤ mu (hyloStep M.toMonoRelator c h') ≫ T :=
  mu_le <|
    calc hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h') ≫ T)
        = c ≫ M.map (mu (hyloStep M.toMonoRelator c h')) ≫ M.map T ≫ h := by
          rw [hyloStep, ← M.map_comp, Relation.comp_assoc]
      _ ≤ c ≫ M.map (mu (hyloStep M.toMonoRelator c h')) ≫ h' ≫ T := comp_mono le_rfl (comp_mono le_rfl hT)
      _ = hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h')) ≫ T := by
          simp only [hyloStep, Relation.comp_assoc]
      _ = mu (hyloStep M.toMonoRelator c h') ≫ T := by rw [hyloStep_mu]

/-- **`hyloFusion`**: `h T = F(T) h' ⟹ (μX. c F(X) h) T = μX. c F(X) h'`, for `T : B → B'`, under the premises of
    `hyloUP` (it is the uniqueness of the solution that gives `⊒`). `(μ T)` is a fixed point of `X ↦ c F(X) h'` by
    `F(μ T) = F(μ) F(T)` and `hyloStep_mu`. -/
theorem hyloFusion (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B B') (hT : h ≫ T = M.map T ≫ h')
    (mem : ∀ T, _root_.Rel (M.F T) T)
    (loc : ∀ {X Y : Type} (R S : _root_.Rel X Y) (s : M.F X), (∀ x, mem X s x → ∀ y, R x y ↔ S x y) →
      ∀ t, M.map R s t ↔ M.map S s t)
    (wf : ∀ a, Acc (fun x a => ∃ s, c a s ∧ mem A s x) a) :
    mu (hyloStep M.toMonoRelator c h) ≫ T = mu (hyloStep M.toMonoRelator c h') :=
  (hyloUP M.toMonoRelator c h' mem loc wf _).1 <| Eq.symm <|
    calc hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h) ≫ T)
        = c ≫ M.map (mu (hyloStep M.toMonoRelator c h)) ≫ M.map T ≫ h' := by
          rw [hyloStep, ← M.map_comp, Relation.comp_assoc]
      _ = c ≫ M.map (mu (hyloStep M.toMonoRelator c h)) ≫ h ≫ T := by rw [hT]
      _ = hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h)) ≫ T := by
          simp only [hyloStep, Relation.comp_assoc]
      _ = mu (hyloStep M.toMonoRelator c h) ≫ T := by rw [hyloStep_mu]

end HyloFusion

/-! ### The initial algebra of a relator -/

-- declares into `Rel.Core.Rel`, beside `graph_recip_graph`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false in
/-- `f f° = 𝟙` for an injective `f` (the set model's reading of `f` monic). -/
theorem Rel.graph_comp_recip_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    graph f ≫ (graph f)° = 𝟙 α :=
  funext fun a => funext fun a' => propext ⟨fun h => hf ((graph_recip_graph f f a a').1 h), fun h => h ▸ (graph_recip_graph f f a a).2 rfl⟩

set_option linter.dupNamespace false in
/-- `[f, g]` of two graphs is the graph of the case split. -/
theorem Rel.junc_graph {α β γ : Type} (f : α → γ) (g : β → γ) : junc (graph f) (graph g) = graph (Sum.elim f g) :=
  funext fun s => funext fun c => propext <| by cases s <;> simp [junc, inl, inr, graph, union_apply, comp_apply]

set_option linter.dupNamespace false in
/-- `f° f = 𝟙` for a surjective `f` (the set model's reading of `f` split epi). -/
theorem Rel.recip_comp_graph_of_surjective {α β : Type} {f : α → β} (hf : Function.Surjective f) :
    (graph f)° ≫ graph f = 𝟙 β :=
  funext fun b => funext fun b' => propext ⟨fun ⟨_, h1, h2⟩ => (h1 : b = _).trans (h2 : b' = _).symm,
    fun h => let ⟨a, ha⟩ := hf b; ⟨a, (ha.symm : b = f a), ((ha.trans h).symm : b' = f a)⟩⟩

/-- An initial `F`-algebra (B&dM 6.1): `α : F(A) → A` such that `α X = F(X) h` has the one solution `⦇h⦈`, the
    hylomorphism `μX. α° F(X) h` (B&dM 6.2). Fields over `MonoRelator`, as `hyloUP`, so the lax power relator fits. -/
structure InitialAlgebra (M : MonoRelator) (A : Type) where
  alpha : M.F A → A
  fold_up {B : Type} (h : _root_.Rel (M.F B) B) (X : _root_.Rel A B) :
    graph alpha ≫ X = M.map X ≫ h ↔ X = mu (hyloStep M (graph alpha)° h)

namespace InitialAlgebra

/-- The fold `⦇h⦈ = μX. α° F(X) h`. -/
abbrev fold {M : MonoRelator} {A B : Type} (I : InitialAlgebra M A) (h : _root_.Rel (M.F B) B) : _root_.Rel A B :=
  mu (hyloStep M (graph I.alpha)° h)

/-- The set model's initial algebra: `α` a bijection (`α α° = 𝟙`, `α° α = 𝟙`) with `α° ∋ᶠ` well-founded and `F(R)`
    local at `∋ᶠ`. `α X = F(X) h` is `X = α° F(X) h` because `α` is an isomorphism, and that is `hyloUP`. -/
def ofWf {M : MonoRelator} {A : Type} (alpha : M.F A → A) (inj : graph alpha ≫ (graph alpha)° = 𝟙 _)
    (surj : (graph alpha)° ≫ graph alpha = 𝟙 _) (mem : ∀ T, _root_.Rel (M.F T) T)
    (loc : ∀ {X Y : Type} (R S : _root_.Rel X Y) (s : M.F X), (∀ x, mem X s x → ∀ y, R x y ↔ S x y) →
      ∀ t, M.map R s t ↔ M.map S s t)
    (wf : ∀ a, Acc (fun x a => ∃ s, (graph alpha)° a s ∧ mem A s x) a) : InitialAlgebra M A where
  alpha := alpha
  fold_up h X := Iff.trans
    ⟨fun e => calc X = ((graph alpha)° ≫ graph alpha) ≫ X := by rw [surj, Relation.eq_comp]
        _ = (graph alpha)° ≫ M.map X ≫ h := by rw [Relation.comp_assoc, e]
        _ = hyloStep M (graph alpha)° h X := rfl,
     fun e => calc graph alpha ≫ X = graph alpha ≫ hyloStep M (graph alpha)° h X := congrArg (graph alpha ≫ ·) e
        _ = (graph alpha ≫ (graph alpha)°) ≫ M.map X ≫ h := (Relation.comp_assoc ..).symm
        _ = M.map X ≫ h := by rw [inj, Relation.eq_comp]⟩
    (hyloUP M (graph alpha)° h mem loc wf X)

variable {M : MonoRelator} {A B : Type} (I : InitialAlgebra M A)

/-- Cancellation (B&dM 6.1 at `X = ⦇h⦈`): `α ⦇h⦈ = F(⦇h⦈) h`. -/
theorem fold_cancel (h : _root_.Rel (M.F B) B) : graph I.alpha ≫ I.fold h = M.map (I.fold h) ≫ h := (I.fold_up h _).2 rfl

variable {R : Relator} (I : InitialAlgebra R.toMonoRelator A)

/-- Reflection (B&dM 6.1 at `h = α`): `⦇α⦈ = 𝟙`, since `α 𝟙 = F(𝟙) α`. -/
theorem fold_alpha : I.fold (graph I.alpha) = 𝟙 A :=
  Eq.symm <| (I.fold_up _ _).1 <|
    calc graph I.alpha ≫ 𝟙 A = graph I.alpha := Relation.comp_eq
      _ = 𝟙 _ ≫ graph I.alpha := Relation.eq_comp.symm
      _ = R.map (𝟙 A) ≫ graph I.alpha := by rw [R.map_id]

/-- Fusion (B&dM 6.1, the fusion law): `h T = F(T) h' ⟹ ⦇h⦈ T = ⦇h'⦈`, by the universal property at `⦇h⦈ T`. -/
theorem fold_fusion {B' : Type} (h : _root_.Rel (R.F B) B) (h' : _root_.Rel (R.F B') B') (T : _root_.Rel B B')
    (hT : h ≫ T = R.map T ≫ h') : I.fold h ≫ T = I.fold h' :=
  (I.fold_up h' _).1 <|
    calc graph I.alpha ≫ I.fold h ≫ T = (graph I.alpha ≫ I.fold h) ≫ T := (Relation.comp_assoc ..).symm
      _ = (R.map (I.fold h) ≫ h) ≫ T := by rw [I.fold_cancel]
      _ = R.map (I.fold h) ≫ R.map T ≫ h' := by rw [Relation.comp_assoc, hT]
      _ = R.map (I.fold h ≫ T) ≫ h' := by rw [← Relation.comp_assoc, R.map_comp]

end InitialAlgebra

end Rel.Core
