import Rel.Programs.Prelude
import Rel.Lang.PreludeStar
import Rel.Programs.Prelude.SourceLean

/-! # Closure laws of freyd §6.7 `AOP/A6_7.lean` that `Rel/Programs/Aop/A6_7.lean` cannot state point-free

`cstar T` is `T∗` (`Rel.Core.Rel.kstar_def`), unfolded to the `μ` these proofs induct on. `θ` is a `μ` of a Lean
function, and `Λ(R∗)` needs a domain premise, so the rows stay here. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

section Core
variable {α β : Type}

/-- `R*` of a relation `T`: the prelude's `star`. -/
abbrev cstar (T : _root_.Rel α α) : _root_.Rel α α := mu fun X => 𝟙 α ⊔ T ≫ X

theorem id_le_cstar (T : _root_.Rel α α) : 𝟙 α ≤ cstar T :=
  fun a b (e : a = b) Y hY => hY a b (Or.inl e)

theorem comp_cstar_le (T : _root_.Rel α α) : T ≫ cstar T ≤ cstar T :=
  fun a b ⟨c, hT, hS⟩ Y hY => hY a b (Or.inr ⟨c, hT, hS Y hY⟩)

theorem le_cstar (T : _root_.Rel α α) : T ≤ cstar T :=
  fun a b h Y hY =>
    hY a b (Or.inr ⟨b, h, hY b b (Or.inl rfl)⟩)

theorem cstar_trans (T : _root_.Rel α α) : cstar T ≫ cstar T ≤ cstar T :=
  fun a b ⟨c, h1, h2⟩ => by
    refine h1 (fun a c => ∀ b, cstar T c b → cstar T a b) (fun a c h b hb => ?_) b h2
    rcases h with rfl | ⟨d, hT, hd⟩
    · exact hb
    · exact (comp_cstar_le T) a b ⟨d, hT, hd b hb⟩

theorem cstar_comp_le (T : _root_.Rel α α) : cstar T ≫ T ≤ cstar T :=
  fun a b ⟨c, hs, hT⟩ =>
    (cstar_trans T) a b ⟨c, hs, (le_cstar T) c b hT⟩

/-- `μX : S ∪ X T = S T*`: the linear recursion with the closure on the right. -/
theorem mu_comp_cstar (T : _root_.Rel α α) (S : _root_.Rel β α) :
    mu (fun X => S ⊔ X ≫ T) = S ≫ cstar T :=
  _root_.le_antisymm
    (mu_le (fun a b h => by
      rcases h with h | ⟨d, ⟨c, hS, hs⟩, hT⟩
      · exact ⟨b, h, (id_le_cstar T) b b rfl⟩
      · exact ⟨c, hS, (cstar_comp_le T) c b ⟨d, hs, hT⟩⟩))
    (fun a b ⟨c, hS, hs⟩ => by
      refine hs (fun c b => mu (fun X => S ⊔ X ≫ T) a c → mu (fun X => S ⊔ X ≫ T) a b)
        (fun c b h hM => ?_) (fun Y hY => hY a c (Or.inl hS))
      rcases h with rfl | ⟨d, hT, hd⟩
      · exact hM
      · exact hd fun Y hY => hY a d (Or.inr ⟨c, hM Y hY, hT⟩))

/-- `θ(𝟘,S) = 𝟘 ∪ (μX : S ∪ (X T − 𝟘)) = S T*`: `− 𝟘` and `𝟘 ∪` change nothing, then `mu_comp_cstar`. -/
theorem theta_zero_left (T : _root_.Rel α α) (S : _root_.Rel β α) :
    ⊥ ⊔ mu (fun X => S ⊔ sdiff (X ≫ T) ⊥) = S ≫ cstar T := by
  have : (fun X : _root_.Rel β α => S ⊔ sdiff (X ≫ T) ⊥) = fun X => S ⊔ X ≫ T :=
    funext fun X => Core.Rel.ext fun a b => ⟨Or.imp id (·.1), Or.imp id (fun h => ⟨h, id⟩)⟩
  rw [this, ← mu_comp_cstar]
  exact Core.Rel.ext fun a b => ⟨fun h => h.elim False.elim id, Or.inr⟩

/-- `θ(P,𝟘) = P ∪ (μX : 𝟘 ∪ (X T − P)) = P`: `𝟘` is a prefixed point, as `𝟘 T − P = 𝟘`. -/
theorem theta_zero_right (T : _root_.Rel α α) (P : _root_.Rel β α) :
    P ⊔ mu (fun X => ⊥ ⊔ sdiff (X ≫ T) P) = P := by
  have : mu (fun X : _root_.Rel β α => ⊥ ⊔ sdiff (X ≫ T) P) = ⊥ :=
    _root_.le_antisymm (mu_le (fun a b h => h.elim id fun ⟨⟨c, f, _⟩, _⟩ => f)) (fun _ _ h => h.elim)
  rw [this]
  exact Core.Rel.ext fun a b => ⟨fun h => h.elim id False.elim, Or.inl⟩

end Core

open Rel.Programs Rel.Programs.prelude in
/-- freyd `Λ_star` (06-recursive.typ:540): `Λ` is partial (a set must be a finite sorted list), so the sets of `R R∗`
    are assumed to exist, as freyd's power allegory has `Λ` total. -/
theorem lam_star {A : Obj} (R : _root_.Rel A.El A.El)
    (h : preludeLean.dom (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) = 𝟙 A.El) :
    lamDen (prelude.star.rel (𝟙 A.El) R) ≫ elemsDen° =
      Core.Rel.rpair (lamDen (𝟙 A.El) ≫ elemsDen°)
        (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) ≫ prelude.cup.rel (X0 := A) := by
  have hf : 𝟙 A.El ⊔ R ≫ prelude.star.rel (𝟙 A.El) R = prelude.star.rel (𝟙 A.El) R := by
    simpa only [rel_den, rel_hom] using preludeLean.starFix R
  conv_lhs => rw [← hf]
  simpa only [rel_den, rel_hom] using preludeLean.lamUnion _ _ ((_root_.Rel.Lang.dom_pair _).symm.trans
    ((Rel.Lang.lamSet_dom _).2 fun a => ⟨[a], fun c (e : a = c) => e ▸ List.mem_singleton_self a⟩))
    ((_root_.Rel.Lang.dom_pair _).symm.trans h)

end Rel.Lang
