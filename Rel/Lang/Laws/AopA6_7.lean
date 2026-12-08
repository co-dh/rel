import Rel.Programs.Prelude
import Rel.Lang.PreludeStar

/-! # Closure laws of freyd §6.7 `AOP/A6_7.lean`, on the concrete core

`star T = μX : 𝟙 ∪ T X` is `Core.Rel.mu`; the laws are about any `T`, then `Rel.Lang.Tm.<name>_den` reads each off
`Tm.den`, where `star(R)` is the row `star` given `R` (`Tm.star_den`), so that `Rel/Programs/Aop/A6_7.lean` states
it as `theorem <name> … by Rel.Lang.Tm.<name>_den`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

section Core
variable {α β : Type}

/-- `R*` of a relation `T`: the prelude's `star`. -/
abbrev cstar (T : _root_.Rel α α) : _root_.Rel α α := mu fun X => 𝟙 α ⊔ T ∘r X

theorem id_le_cstar (T : _root_.Rel α α) : 𝟙 α ≤ cstar T :=
  fun a b (e : a = b) Y hY => hY a b (Or.inl e)

theorem comp_cstar_le (T : _root_.Rel α α) : T ∘r cstar T ≤ cstar T :=
  fun a b ⟨c, hT, hS⟩ Y hY => hY a b (Or.inr ⟨c, hT, hS Y hY⟩)

theorem le_cstar (T : _root_.Rel α α) : T ≤ cstar T :=
  fun a b h Y hY =>
    hY a b (Or.inr ⟨b, h, hY b b (Or.inl rfl)⟩)

theorem cstar_trans (T : _root_.Rel α α) : cstar T ∘r cstar T ≤ cstar T :=
  fun a b ⟨c, h1, h2⟩ => by
    refine h1 (fun a c => ∀ b, cstar T c b → cstar T a b) (fun a c h b hb => ?_) b h2
    rcases h with rfl | ⟨d, hT, hd⟩
    · exact hb
    · exact (comp_cstar_le T) a b ⟨d, hT, hd b hb⟩

theorem cstar_comp_le (T : _root_.Rel α α) : cstar T ∘r T ≤ cstar T :=
  fun a b ⟨c, hs, hT⟩ =>
    (cstar_trans T) a b ⟨c, hs, (le_cstar T) c b hT⟩

theorem preorder_prefixed {T X : _root_.Rel α α} (hr : 𝟙 α ≤ X) (ht : X ∘r X ≤ X) (hT : T ≤ X) :
    𝟙 α ⊔ T ∘r X ≤ X :=
  fun a b h => by
    rcases h with e | ⟨c, h1, h2⟩
    · exact hr a b e
    · exact ht a b ⟨c, hT a c h1, h2⟩

theorem cstar_le_of_preorder {T X : _root_.Rel α α} (hr : 𝟙 α ≤ X) (ht : X ∘r X ≤ X) (hT : T ≤ X) : cstar T ≤ X :=
  mu_le (preorder_prefixed hr ht hT)

theorem cstar_simulation {A : _root_.Rel β β} {B : _root_.Rel α β} {C : _root_.Rel α α} (h : B ∘r A ≤ C ∘r B) :
    B ∘r cstar A ≤ cstar C ∘r B :=
  fun a b ⟨c, hB, hs⟩ => by
    refine hs (fun c b => ∀ a, B a c → (cstar C ∘r B) a b) (fun c b h' a hB => ?_) a hB
    · rcases h' with rfl | ⟨d, hA, hd⟩
      · exact ⟨a, (id_le_cstar C) a a rfl, hB⟩
      · obtain ⟨e, hC, hBe⟩ := h a d ⟨c, hB, hA⟩
        obtain ⟨f, hs, hBf⟩ := hd e hBe
        exact ⟨f, (comp_cstar_le C) a f ⟨e, hC, hs⟩, hBf⟩

theorem cstar_simulation_step {A : _root_.Rel β β} {B : _root_.Rel α β} {C : _root_.Rel α α} (h : B ∘r A ≤ C ∘r B) :
    (cstar C ∘r B) ∘r A ≤ cstar C ∘r B :=
  fun a x ⟨d, ⟨c, hs, hB⟩, hA⟩ =>
    let ⟨e, hC, hBe⟩ := h c x ⟨d, hB, hA⟩
    ⟨e, (cstar_comp_le C) a e ⟨c, hs, hC⟩, hBe⟩

theorem comp_star_body_le {A : _root_.Rel β β} {B : _root_.Rel α β} {C : _root_.Rel α α} (h : B ∘r A ≤ C ∘r B)
    (Z : _root_.Rel β β) : B ∘r (𝟙 β ⊔ A ∘r Z) ≤ B ⊔ C ∘r (B ∘r Z) :=
  fun a b ⟨c, hB, h'⟩ => by
    rcases h' with rfl | ⟨d, hA, hZ⟩
    · exact Or.inl hB
    · obtain ⟨e, hC, hBe⟩ := h a d ⟨c, hB, hA⟩
      exact Or.inr ⟨e, hC, d, hBe, hZ⟩

/-- `μX : S ∪ X T = S T*`: the linear recursion with the closure on the right. -/
theorem mu_comp_cstar (T : _root_.Rel α α) (S : _root_.Rel β α) :
    mu (fun X => S ⊔ X ∘r T) = S ∘r cstar T :=
  _root_.le_antisymm
    (mu_le (fun a b h => by
      rcases h with h | ⟨d, ⟨c, hS, hs⟩, hT⟩
      · exact ⟨b, h, (id_le_cstar T) b b rfl⟩
      · exact ⟨c, hS, (cstar_comp_le T) c b ⟨d, hs, hT⟩⟩))
    (fun a b ⟨c, hS, hs⟩ => by
      refine hs (fun c b => mu (fun X => S ⊔ X ∘r T) a c → mu (fun X => S ⊔ X ∘r T) a b)
        (fun c b h hM => ?_) (fun Y hY => hY a c (Or.inl hS))
      rcases h with rfl | ⟨d, hT, hd⟩
      · exact hM
      · exact hd fun Y hY => hY a d (Or.inr ⟨c, hM Y hY, hT⟩))

/-- `θ(𝟘,S) = 𝟘 ∪ (μX : S ∪ (X T − 𝟘)) = S T*`: `− 𝟘` and `𝟘 ∪` change nothing, then `mu_comp_cstar`. -/
theorem theta_zero_left (T : _root_.Rel α α) (S : _root_.Rel β α) :
    ⊥ ⊔ mu (fun X => S ⊔ sdiff (X ∘r T) ⊥) = S ∘r cstar T := by
  have : (fun X : _root_.Rel β α => S ⊔ sdiff (X ∘r T) ⊥) = fun X => S ⊔ X ∘r T :=
    funext fun X => Core.Rel.ext fun a b => ⟨Or.imp id (·.1), Or.imp id (fun h => ⟨h, id⟩)⟩
  rw [this, ← mu_comp_cstar]
  exact Core.Rel.ext fun a b => ⟨fun h => h.elim False.elim id, Or.inr⟩

/-- `θ(P,𝟘) = P ∪ (μX : 𝟘 ∪ (X T − P)) = P`: `𝟘` is a prefixed point, as `𝟘 T − P = 𝟘`. -/
theorem theta_zero_right (T : _root_.Rel α α) (P : _root_.Rel β α) :
    P ⊔ mu (fun X => ⊥ ⊔ sdiff (X ∘r T) P) = P := by
  have : mu (fun X : _root_.Rel β α => ⊥ ⊔ sdiff (X ∘r T) P) = ⊥ :=
    _root_.le_antisymm (mu_le (fun a b h => h.elim id fun ⟨⟨c, f, _⟩, _⟩ => f)) (fun _ _ h => h.elim)
  rw [this]
  exact Core.Rel.ext fun a b => ⟨fun h => h.elim id False.elim, Or.inl⟩

/-- `R* = 𝟙 ∪ R R*`: the fixed point of the body, which is monotonic. -/
theorem cstar_unfold (T : _root_.Rel α α) : cstar T = 𝟙 α ⊔ T ∘r cstar T :=
  (mu_fix (fun X Y h => fun a b hx => by
    rcases hx with hx | ⟨c, hT, hX⟩
    · exact Or.inl hx
    · exact Or.inr ⟨c, hT, h c b hX⟩)).symm

end Core

theorem Tm.star_den {A : Obj} (T : _root_.Rel (Obj.El A) (Obj.El A)) (ρ : Val) :
    Tm.argDen ρ (Tm.prim (rowOf "star") : Tm A A) [⟨A, A, T⟩] = cstar T := by
  simp only [Tm.argDen, Prim.den_star]

/-- `star(R)` as a term. -/
abbrev Tm.star {A : Obj} (R : Tm A A) : Tm A A := Tm.arg (Tm.prim (rowOf "star") : Tm A A) R

end Rel.Lang
