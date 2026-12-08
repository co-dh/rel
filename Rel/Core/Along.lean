/-
  The three operations along a map `f : α ⟶ β` on the coreflexives (sets) `P ≤ 𝟙α`, `Q ≤ 𝟙β`
  (`doc/rel-architecture.zh.typ`, the section on `f*`, `∃_f`, `∀_f`): `pull f Q = f*(Q)`, `any f P = ∃_f(P)`,
  `every f P = ∀_f(P)`. Each body is a composition of existing operators; constructive.
-/
module

public import Rel.Core.Div

-- exposed: the bodies are unfolded by the denotation proofs
@[expose] public section

-- declares into `Rel.Core.Rel`: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel.Core.Rel

universe u v

variable {α : Type u} {β : Type v}

-- named although each is one line: the three are the concepts the theorems T1–T4 are about (owner's exception)

/-- `f*(Q) = 𝟙 ∩ f ≫ Q ≫ f°`: the `a` whose `f`-image lies in `Q` (some `b` with `a f b`, `b Q`). -/
def pull (f : Rel α β) (Q : Rel β β) : Rel α α := 𝟙 α ⊓ f ∘r Q ∘r f°

/-- `∃_f(P) = 𝟙 ∩ f° ≫ P ≫ f`: the `b` with some `a` in `P` mapped to it. -/
def any (f : Rel α β) (P : Rel α α) : Rel β β := 𝟙 β ⊓ f° ∘r P ∘r f

/-- `∀_f(P) = 𝟙 ∩ ldiv f (P ≫ f)`: the `b` all of whose `f`-preimages lie in `P` (every `b ∉ ran f` too). -/
def every (f : Rel α β) (P : Rel α α) : Rel β β := 𝟙 β ⊓ ldiv f (P ∘r f)

/-- The coreflexives of `β` (sets), the carrier of the adjunctions along a map. -/
abbrev Cor (β : Type v) : Type v := {X : Rel β β // X ≤ 𝟙 β}

/-- The coreflexives of `α` inside the domain of `f`. -/
abbrev Dom (f : Rel α β) : Type u := {P : Rel α α // P ≤ 𝟙 α ∧ P ≤ f ∘r f°}

/-- T1 `f* ⊣ ∀_f` on coreflexives: `f*(X) ≤ P ↔ X ≤ ∀_f(P)`, by `galois_ldiv` and `f ≫ X ≤ P ≫ f ↔ f*(X) ≤ P`. -/
theorem galois_pull_every (f : Rel α β) :
    GaloisConnection (α := Cor β) (β := Cor α)
      (fun X => ⟨pull f X.1, inf_le_left⟩) (fun P => ⟨every f P.1, inf_le_left⟩) :=
  fun ⟨X, hX⟩ ⟨P, hP⟩ => by
  show pull f X ≤ P ↔ X ≤ every f P
  have key : f ∘r X ≤ P ∘r f ↔ pull f X ≤ P := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rintro a _ ⟨rfl, b, hf, c, hx, -⟩
      obtain ⟨a', hPa, -⟩ := h a c ⟨b, hf, hx⟩
      obtain rfl := hP a a' hPa
      exact hPa
    · rintro a c ⟨b, hf, hx⟩
      obtain rfl := hX b c hx
      exact ⟨a, h a a ⟨rfl, b, hf, b, hx, hf⟩, hf⟩
  refine ⟨fun h => fun b c hx => ⟨hX b c hx, ?_⟩, fun h => key.1 ((galois_ldiv f _ _).2 ?_)⟩
  · exact ((galois_ldiv f _ _).1 (key.2 h)) b c hx
  · exact fun b c hx => (h b c hx).2

/-! ### Adjunction `∃_f ⊣ f*` on coreflexives (ADJ-C2) -/

/-- `∃_f ⊣ f*` from the coreflexives inside the domain of a simple `f`: `⇐` uses only that `f` is simple
(`f° ≫ f ≤ 𝟙`), `⇒` that `P` is a coreflexive inside the domain of `f`. -/
theorem galois_any_pull {f : Rel α β} (hf : f° ∘r f ≤ 𝟙 β) :
    GaloisConnection (α := Dom f) (β := Rel β β) (fun P => any f P.1)
      (fun Q => ⟨pull f Q,inf_le_left, fun a a' ⟨e, b, hb, _⟩ => by subst e; exact ⟨b, hb, hb⟩⟩) :=
  fun ⟨P, hP, hd⟩ Q => show any f P ≤ Q ↔ P ≤ pull f Q from ⟨fun h => by
    intro a a' ha
    have e : a = a' := hP a a' ha
    subst e
    obtain ⟨b, hb, _⟩ := hd a a ha
    exact ⟨rfl, b, hb, b, h b b ⟨rfl, a, hb, a, ha, hb⟩, hb⟩, fun h => by
    intro b b' ⟨hb, x, hx, y, hP, hy⟩
    obtain ⟨hxy, c, hc, d, hQ, hd⟩ := h x y hP
    subst hxy hb
    have h1 : c = b := hf c b ⟨x, hc, hx⟩
    have h2 : d = b := hf d b ⟨x, hd, hy⟩
    subst h1 h2
    exact hQ⟩

-- `P ≤ 𝟙` is needed: for `a ≠ a'` with `a f b`, `a' f b`, `P a a'` puts `b` in the right side only; `Q ≤ 𝟙` is not.
/-- Frobenius: `∃_f(P ∩ f*(Q)) = ∃_f(P) ∩ Q` for simple `f` and a coreflexive `P`. -/
theorem any_inter_pull {f : Rel α β} {P : Rel α α} {Q : Rel β β} (hf : f° ∘r f ≤ 𝟙 β) (hP : P ≤ 𝟙 α) :
    any f (P ⊓ pull f Q) = any f P ⊓ Q :=
  have s : ∀ {a b c}, f a b → f a c → b = c := fun h₁ h₂ => hf _ _ ⟨_, h₁, h₂⟩
  ext fun b b' => ⟨fun ⟨e, a, h₁, a', ⟨hP', _, c, hc, d, hQ, hd⟩, h₂⟩ => by
      obtain rfl : a = a' := hP _ _ hP'
      obtain rfl : c = d := s hc hd
      obtain rfl : b = b' := e
      obtain rfl : c = b := s hc h₂
      exact ⟨⟨rfl, a, h₁, a, hP', h₂⟩, hQ⟩,
    fun ⟨⟨e, a, h₁, a', hP', h₂⟩, hQ⟩ => by
      obtain rfl : a = a' := hP _ _ hP'
      obtain rfl : b = b' := e
      exact ⟨rfl, a, h₁, a, ⟨hP', rfl, b, h₁, b, hQ, h₁⟩, h₂⟩⟩

/-! ### Composition (ADJ-C4)
  `any_comp` and `pull_comp` need no coreflexivity hypothesis. Beck–Chevalley is `any_comp` at `g := g°`, since
  `pull g X = any g° X` by `recip_recip`. -/

-- `P ≤ 𝟙` is needed: for `P x z` with `x ≠ z`, `f x y`, `f z w`, `g y c`, `g w c`, `y ≠ w`, the left side holds, the right not
theorem any_comp (f : Rel α β) {γ : Type _} (g : Rel β γ) (P : Rel α α) (hP : P ≤ 𝟙 α) :
    any (f ∘r g) P = any g (any f P) := by
  apply Rel.ext; intro a c
  simp only [any, inter_apply, comp_apply, recip_apply]
  constructor
  · rintro ⟨rfl, x, ⟨y, hxy, hya⟩, z, hxz, w, hzw, hwa⟩
    obtain rfl : x = z := hP _ _ hxz
    exact ⟨rfl, y, hya, y, ⟨rfl, x, hxy, x, hxz, hxy⟩, hya⟩
  · rintro ⟨rfl, y, hya, z, ⟨rfl, u, hu, v, huv, hvz⟩, hzc⟩
    exact ⟨rfl, u, ⟨y, hu, hya⟩, v, huv, y, hvz, hzc⟩

theorem pull_comp (f : Rel α β) {γ : Type _} (g : Rel β γ) (Q : Rel γ γ) (hQ : Q ≤ 𝟙 γ) :
    pull (f ∘r g) Q = pull f (pull g Q) := by
  apply Rel.ext; intro a c
  simp only [pull, inter_apply, comp_apply, recip_apply]
  constructor
  · rintro ⟨rfl, y, ⟨x, hax, hxy⟩, z, hyz, w, hcw, hwz⟩
    obtain rfl : y = z := hQ _ _ hyz
    exact ⟨rfl, x, hax, x, ⟨rfl, y, hxy, y, hyz, hxy⟩, hax⟩
  · rintro ⟨rfl, b, hab, b', ⟨rfl, d, hbd, e, hde, heb⟩, -⟩
    exact ⟨rfl, d, ⟨b, hab, hbd⟩, e, hde, b, hab, heb⟩

/-- `𝓓 ⊣ (· ≫ ⊤)` (table 0.1a row `𝓓 ⊣ ·⊤`), `𝓓 R = 𝟙 ∩ R R°` the domain coreflexive: `𝓓 R ≤ A ↔ R ≤ A ⊤`. -/
theorem galois_dom_top :
    GaloisConnection (α := Rel α β) (β := Cor α) (fun R => ⟨𝟙 α ⊓ R ∘r R°, inf_le_left⟩) (fun A => A.1 ∘r ⊤) :=
  fun R ⟨A, hA⟩ => by
  show 𝟙 α ⊓ R ∘r R° ≤ A ↔ R ≤ A ∘r ⊤
  refine ⟨fun h a b hR => ⟨a, h a a ⟨rfl, b, hR, hR⟩, trivial⟩, fun h a _ ⟨e, b, hR, _⟩ => ?_⟩
  subst e
  obtain ⟨c, hc, -⟩ := h a b hR
  obtain rfl := hA a c hc
  exact hc

/-- `𝓡 ⊣ (⊤ ≫ ·)` (row `𝓡 ⊣ ⊤·`), `𝓡 R = 𝟙 ∩ R° R` the range coreflexive: `𝓡 R ≤ A ↔ R ≤ ⊤ A`. -/
theorem galois_ran_top :
    GaloisConnection (α := Rel α β) (β := Cor β) (fun R => ⟨𝟙 β ⊓ R° ∘r R, inf_le_left⟩) (fun A => ⊤ ∘r A.1) :=
  fun R ⟨A, hA⟩ => by
  show 𝟙 β ⊓ R° ∘r R ≤ A ↔ R ≤ ⊤ ∘r A
  refine ⟨fun h a b hR => ⟨b, trivial, h b b ⟨rfl, a, hR, hR⟩⟩, fun h b _ ⟨e, a, hR, _⟩ => ?_⟩
  subst e
  obtain ⟨c, -, hc⟩ := h a b hR
  obtain rfl := hA c b hc
  exact hc

end Rel.Core.Rel

end
