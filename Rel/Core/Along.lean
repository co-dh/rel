/-
  The three operations along a map `f : α ⟶ β` on the coreflexives (sets) `P ⊑ 𝟙α`, `Q ⊑ 𝟙β`
  (`doc/rel-architecture.zh.typ`, the section on `f*`, `∃_f`, `∀_f`): `pull f Q = f*(Q)`, `any f P = ∃_f(P)`,
  `every f P = ∀_f(P)`. Each body is a composition of existing operators; constructive.
-/
module

public import Rel.Core.Div

-- exposed: the bodies are unfolded by the denotation proofs
@[expose] public section

namespace Rel.Core.Rel

universe u v

variable {α : Type u} {β : Type v}

-- named although each is one line: the three are the concepts the theorems T1–T4 are about (owner's exception)

/-- `f*(Q) = 𝟙 ∩ f ≫ Q ≫ f°`: the `a` whose `f`-image lies in `Q` (some `b` with `a f b`, `b Q`). -/
def pull (f : Rel α β) (Q : Rel β β) : Rel α α := 𝟙 α ∩ f ≫ Q ≫ f°

/-- `∃_f(P) = 𝟙 ∩ f° ≫ P ≫ f`: the `b` with some `a` in `P` mapped to it. -/
def any (f : Rel α β) (P : Rel α α) : Rel β β := 𝟙 β ∩ f° ≫ P ≫ f

/-- `∀_f(P) = 𝟙 ∩ ldiv f (P ≫ f)`: the `b` all of whose `f`-preimages lie in `P` (every `b ∉ ran f` too). -/
def every (f : Rel α β) (P : Rel α α) : Rel β β := 𝟙 β ∩ ldiv f (P ≫ f)

/-- T1 `f* ⊣ ∀_f` on coreflexives: `f*(X) ⊑ P ↔ X ⊑ ∀_f(P)`, by `le_ldiv_iff` and `f ≫ X ⊑ P ≫ f ↔ f*(X) ⊑ P`. -/
theorem pull_le_iff_le_every {f : Rel α β} {X : Rel β β} {P : Rel α α} :
    X ⊑ 𝟙 β → P ⊑ 𝟙 α → (pull f X ⊑ P ↔ X ⊑ every f P) := fun hX hP => by
  have key : f ≫ X ⊑ P ≫ f ↔ pull f X ⊑ P := by
    refine ⟨fun h => le_iff.2 ?_, fun h => le_iff.2 ?_⟩
    · rintro a _ ⟨rfl, b, hf, c, hx, -⟩
      obtain ⟨a', hPa, -⟩ := le_iff.1 h a c ⟨b, hf, hx⟩
      obtain rfl := le_iff.1 hP a a' hPa
      exact hPa
    · rintro a c ⟨b, hf, hx⟩
      obtain rfl := le_iff.1 hX b c hx
      exact ⟨a, le_iff.1 h a a ⟨rfl, b, hf, b, hx, hf⟩, hf⟩
  refine ⟨fun h => le_iff.2 fun b c hx => ⟨le_iff.1 hX b c hx, ?_⟩, fun h => key.1 (le_ldiv_iff.1 ?_)⟩
  · exact le_iff.1 (le_ldiv_iff.2 (key.2 h)) b c hx
  · exact le_iff.2 fun b c hx => (le_iff.1 h b c hx).2

/-! ### Adjunction `∃_f ⊣ f*` on coreflexives (ADJ-C2) -/

/-- `⇐`: uses only that `f` is simple (`f° ≫ f ⊑ 𝟙`). -/
theorem any_le_of_le_pull {f : Rel α β} {P : Rel α α} {Q : Rel β β} (hf : f° ≫ f ⊑ 𝟙 β)
    (h : P ⊑ pull f Q) : any f P ⊑ Q := by
  rw [le_iff] at hf h ⊢
  intro b b' ⟨hb, x, hx, y, hP, hy⟩
  obtain ⟨hxy, c, hc, d, hQ, hd⟩ := h x y hP
  subst hxy hb
  have h1 : c = b := hf c b ⟨x, hc, hx⟩
  have h2 : d = b := hf d b ⟨x, hd, hy⟩
  subst h1 h2
  exact hQ

/-- `⇒`: uses only that `P` is a coreflexive inside the domain of `f` (`P ⊑ f ≫ f°`). -/
theorem le_pull_of_any_le {f : Rel α β} {P : Rel α α} {Q : Rel β β} (hP : P ⊑ 𝟙 α)
    (hd : P ⊑ f ≫ f°) (h : any f P ⊑ Q) : P ⊑ pull f Q := by
  rw [le_iff] at hP hd h ⊢
  intro a a' ha
  have e : a = a' := hP a a' ha
  subst e
  obtain ⟨b, hf, _⟩ := hd a a ha
  exact ⟨rfl, b, hf, b, h b b ⟨rfl, a, hf, a, ha, hf⟩, hf⟩

theorem any_le_iff_le_pull {f : Rel α β} {P : Rel α α} {Q : Rel β β} (hP : P ⊑ 𝟙 α) (_hQ : Q ⊑ 𝟙 β)
    (hf : f° ≫ f ⊑ 𝟙 β) (hd : P ⊑ f ≫ f°) : any f P ⊑ Q ↔ P ⊑ pull f Q :=
  ⟨le_pull_of_any_le hP hd, any_le_of_le_pull hf⟩

-- `P ⊑ 𝟙` is needed: for `a ≠ a'` with `a f b`, `a' f b`, `P a a'` puts `b` in the right side only; `Q ⊑ 𝟙` is not.
/-- Frobenius: `∃_f(P ∩ f*(Q)) = ∃_f(P) ∩ Q` for simple `f` and a coreflexive `P`. -/
theorem any_inter_pull {f : Rel α β} {P : Rel α α} {Q : Rel β β} (hf : f° ≫ f ⊑ 𝟙 β) (hP : P ⊑ 𝟙 α) :
    any f (P ∩ pull f Q) = any f P ∩ Q :=
  have s : ∀ {a b c}, f a b → f a c → b = c := fun h₁ h₂ => le_iff.1 hf _ _ ⟨_, h₁, h₂⟩
  ext fun b b' => ⟨fun ⟨e, a, h₁, a', ⟨hP', _, c, hc, d, hQ, hd⟩, h₂⟩ => by
      obtain rfl : a = a' := le_iff.1 hP _ _ hP'
      obtain rfl : c = d := s hc hd
      obtain rfl : b = b' := e
      obtain rfl : c = b := s hc h₂
      exact ⟨⟨rfl, a, h₁, a, hP', h₂⟩, hQ⟩,
    fun ⟨⟨e, a, h₁, a', hP', h₂⟩, hQ⟩ => by
      obtain rfl : a = a' := le_iff.1 hP _ _ hP'
      obtain rfl : b = b' := e
      exact ⟨rfl, a, h₁, a, ⟨hP', rfl, b, h₁, b, hQ, h₁⟩, h₂⟩⟩

/-! ### Composition (ADJ-C4)
  `any_comp` and `pull_comp` need no coreflexivity hypothesis. Beck–Chevalley is `any_comp` at `g := g°`, since
  `pull g X = any g° X` by `recip_recip`. -/

-- `P ⊑ 𝟙` is needed: for `P x z` with `x ≠ z`, `f x y`, `f z w`, `g y c`, `g w c`, `y ≠ w`, the left side holds, the right not
theorem any_comp (f : Rel α β) {γ : Type _} (g : Rel β γ) (P : Rel α α) (hP : P ⊑ 𝟙 α) :
    any (f ≫ g) P = any g (any f P) := by
  rw [Rel.le_iff] at hP
  apply Rel.ext; intro a c
  simp only [any, inter_apply, comp_apply, recip_apply, Rel.id]
  constructor
  · rintro ⟨rfl, x, ⟨y, hxy, hya⟩, z, hxz, w, hzw, hwa⟩
    obtain rfl : x = z := hP _ _ hxz
    exact ⟨rfl, y, hya, y, ⟨rfl, x, hxy, x, hxz, hxy⟩, hya⟩
  · rintro ⟨rfl, y, hya, z, ⟨rfl, u, hu, v, huv, hvz⟩, hzc⟩
    exact ⟨rfl, u, ⟨y, hu, hya⟩, v, huv, y, hvz, hzc⟩

theorem pull_comp (f : Rel α β) {γ : Type _} (g : Rel β γ) (Q : Rel γ γ) (hQ : Q ⊑ 𝟙 γ) :
    pull (f ≫ g) Q = pull f (pull g Q) := by
  rw [Rel.le_iff] at hQ
  apply Rel.ext; intro a c
  simp only [pull, inter_apply, comp_apply, recip_apply, Rel.id]
  constructor
  · rintro ⟨rfl, y, ⟨x, hax, hxy⟩, z, hyz, w, hcw, hwz⟩
    obtain rfl : y = z := hQ _ _ hyz
    exact ⟨rfl, x, hax, x, ⟨rfl, y, hxy, y, hyz, hxy⟩, hax⟩
  · rintro ⟨rfl, b, hab, b', ⟨rfl, d, hbd, e, hde, heb⟩, -⟩
    exact ⟨rfl, d, ⟨b, hab, hbd⟩, e, hde, b, hab, heb⟩

end Rel.Core.Rel

end
