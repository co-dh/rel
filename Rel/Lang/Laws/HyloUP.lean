module

public import Rel.Lang.Laws.Relator

@[expose] public section

/-! # `hyloUP` and `hyloInd`: the two generic laws of `X = c F(X) h` (architecture §8.4 step 4)

Both are stated on `Core.MonoRelator`, the part of a relator the laws read (`F` and a monotone `F(R)`): `hyloUP` adds
locality of `F(R)` at `∋ᶠ` and well-foundedness of `c ∋ᶠ`, `hyloInd` nothing. `foldUP` `foldrUP` are `hyloUP` at
`PF.relator`, `forest_ind` is `hyloInd` at the composite `E × T(X)`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

section Hylo
variable {A B : Type} (M : Core.MonoRelator) (c : _root_.Rel A (M.F A)) (h : _root_.Rel (M.F B) B)

/-- One unfolding `c F(X) h` of the hylomorphism `μX. c F(X) h`. -/
def hyloStep (X : _root_.Rel A B) : _root_.Rel A B := c ≫ M.map X ≫ h

theorem hyloStep_mono : Monotonic (hyloStep M c h) := fun _ _ hXY =>
  le_iff.2 fun _ _ ⟨s, hs, t, ht, hh⟩ => ⟨s, hs, t, le_iff.1 (M.map_mono hXY) _ _ ht, hh⟩

theorem hyloStep_mu : hyloStep M c h (mu (hyloStep M c h)) = mu (hyloStep M c h) := mu_fix (hyloStep_mono M c h)

/-- **`hyloUP`** (B&dM 2.10 for `c = α°`): if `c ∋ᶠ` is well-founded (`Acc` at every point) and `F(R)` at `s` reads `R`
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

/-- **`hyloInd`**: induction on `μX. c F(X) h`. `P` holds at `a` once it holds, with the value in `μ`, at every point
    `F` reaches from `c a`; only monotonicity of `F(R)` is used (no well-foundedness, so cycles are allowed). -/
theorem hyloInd (P : A → B → Prop)
    (hP : ∀ a s t b, c a s → M.map (fun a b => mu (hyloStep M c h) a b ∧ P a b) s t → h t b → P a b)
    {a : A} {b : B} (hv : mu (hyloStep M c h) a b) : P a b :=
  have hY : hyloStep M c h (fun a b => mu (hyloStep M c h) a b ∧ P a b) ⊑ fun a b => mu (hyloStep M c h) a b ∧ P a b :=
    le_iff.2 fun a b ⟨s, hs, t, ht, hh⟩ =>
      ⟨(Iff.of_eq (congrFun (congrFun (hyloStep_mu M c h) a) b)).1
        ⟨s, hs, t, le_iff.1 (M.map_mono (le_iff.2 fun _ _ h => h.1)) _ _ ht, hh⟩, hP a s t b hs ht hh⟩
  (le_iff.1 (mu_le hY) a b hv).2

end Hylo

section HyloFusion
variable {A B B' : Type} (M : Core.Relator) (c : _root_.Rel A (M.F A))

/-- **`hyloLax`** (lax fusion, B&dM p.260): `F(T) h ⊑ h' T ⟹ μX. c F(X) h ⊑ (μX. c F(X) h') T`, for `T : B' → B`. The right
    side is a prefixed point of `X ↦ c F(X) h` by `F(μ' T) = F(μ') F(T)`, so `mu_le` applies. -/
theorem hyloLax (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B' B) (hT : M.map T ≫ h ⊑ h' ≫ T) :
    mu (hyloStep M.toMonoRelator c h) ⊑ mu (hyloStep M.toMonoRelator c h') ≫ T :=
  mu_le (le_iff.2 fun a b ⟨s, hs, t, ht, hh⟩ => by
    obtain ⟨u, hu, hut⟩ := (M.map_comp _ _ ▸ ht : (M.map _ ≫ M.map T) s t)
    obtain ⟨b', hb', hb'T⟩ := le_iff.1 hT _ _ ⟨t, hut, hh⟩
    exact ⟨b', (Iff.of_eq (congrFun (congrFun (hyloStep_mu M.toMonoRelator c h') a) b')).1 ⟨s, hs, u, hu, hb'⟩, hb'T⟩)

/-- **`hyloFusion`**: `h T = F(T) h' ⟹ (μX. c F(X) h) T = μX. c F(X) h'`, for `T : B → B'`, under the premises of
    `hyloUP` (it is the uniqueness of the solution that gives `⊒`). `(μ T)` is a fixed point of `X ↦ c F(X) h'` by
    `F(μ T) = F(μ) F(T)` and `hyloStep_mu`. -/
theorem hyloFusion (h : _root_.Rel (M.F B) B) (h' : _root_.Rel (M.F B') B') (T : _root_.Rel B B') (hT : h ≫ T = M.map T ≫ h')
    (mem : ∀ T, _root_.Rel (M.F T) T)
    (loc : ∀ {X Y : Type} (R S : _root_.Rel X Y) (s : M.F X), (∀ x, mem X s x → ∀ y, R x y ↔ S x y) →
      ∀ t, M.map R s t ↔ M.map S s t)
    (wf : ∀ a, Acc (fun x a => ∃ s, c a s ∧ mem A s x) a) :
    mu (hyloStep M.toMonoRelator c h) ≫ T = mu (hyloStep M.toMonoRelator c h') :=
  (hyloUP M.toMonoRelator c h' mem loc wf _).1 <| by
    have e := hyloStep_mu M.toMonoRelator c h
    symm
    calc hyloStep M.toMonoRelator c h' (mu (hyloStep M.toMonoRelator c h) ≫ T)
        = c ≫ (M.map (mu (hyloStep M.toMonoRelator c h)) ≫ M.map T) ≫ h' := by rw [M.map_comp]; rfl
      _ = c ≫ M.map (mu (hyloStep M.toMonoRelator c h)) ≫ h ≫ T := by rw [comp_assoc (M.map _), hT]
      _ = hyloStep M.toMonoRelator c h (mu (hyloStep M.toMonoRelator c h)) ≫ T := by simp only [hyloStep, comp_assoc]
      _ = _ := by rw [e]

end HyloFusion

end Rel.Lang
