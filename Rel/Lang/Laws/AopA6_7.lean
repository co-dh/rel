import Rel.Programs.Prelude
import Rel.Lang.PreludeStar
import Rel.Programs.Prelude.SourceLean
import Rel.Lang.Laws.Prog

/-! # Closure rows of freyd §6.7 (`AOP/A6_7.lean`) on plain relations: `θ` and `Λ(R∗)`

`R∗` is Mathlib's `kstar` (`Rel.Core.Rel.kstar_def`); its laws (6.7a–d) are Mathlib's, cited in
`Rel/Programs/Aop/A6_7.lean`. `θ(P,Q) = P ∪ (μX : Q ∪ (X T − P))` (B&dM (6.9)) is stated on `_root_.Rel`, since `−` is
not in the `rel_module` vocabulary, and `Λ(R∗)` carries a domain premise because `Λ` is partial. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel Computability
open Rel.Core.Rel hiding inl inr junc

section Core
variable {α β : Type}

/-- companion (6.9) `closure-theta-zero-left` (p.160), Freyd.Alg.theta_zero_left: `θ(𝟘,S) = S T∗`. -/
theorem theta_zero_left (T : _root_.Rel α α) (S : _root_.Rel β α) :
    ⊥ ⊔ mu (fun X => S ⊔ sdiff (X ≫ T) ⊥) = S ≫ T∗ :=
  calc ⊥ ⊔ mu (fun X => S ⊔ sdiff (X ≫ T) ⊥)
    -- 𝟘 ∪ R = R
    _ = mu (fun X => S ⊔ sdiff (X ≫ T) ⊥) := bot_sup_eq _
    -- R − 𝟘 = R
    _ = mu (fun X => S ⊔ X ≫ T) := by simp only [sdiff_bot]
    -- (6.7.1c) S T∗ = (μX : S ∪ X T)
    _ = S ≫ T∗ := (Rel.Prog.compKstarEqMu T S).symm

/-- companion (6.7h) `closure-theta-zero-right` (p.160), Freyd.Alg.theta_zero_right: `θ(P,𝟘) = P`; `𝟘` is a prefixed
    point of the body. -/
theorem theta_zero_right (T : _root_.Rel α α) (P : _root_.Rel β α) :
    P ⊔ mu (fun X => ⊥ ⊔ sdiff (X ≫ T) P) = P :=
  le_antisymm
    (calc P ⊔ mu (fun X => ⊥ ⊔ sdiff (X ≫ T) P)
      -- 𝟘 ∪ (𝟘 T − P) = 𝟘, so μ ⊑ 𝟘
      _ ≤ P ⊔ ⊥ := sup_le_sup le_rfl (mu_le <|
          calc ⊥ ⊔ sdiff ((⊥ : _root_.Rel β α) ≫ T) P
            -- 𝟘 T = 𝟘
            _ = ⊥ ⊔ sdiff ⊥ P := by rw [zero_comp]
            -- 𝟘 − P = 𝟘
            _ = ⊥ ⊔ ⊥ := by rw [bot_sdiff]
            -- 𝟘 ∪ 𝟘 = 𝟘
            _ ≤ ⊥ := (bot_sup_eq _).le)
      -- R ∪ 𝟘 = R
      _ = P := sup_bot_eq _)
    le_sup_left

end Core

open Rel.Programs Rel.Programs.prelude in
/-- companion `closure-tails` (p.158), freyd `Λ_star` (06-recursive.typ:540): `Λ(R∗) = ⟨Λ𝟙, Λ(R R∗)⟩ ∪`. `Λ` is
    partial (a set must be a finite sorted list), so the sets of `R R∗` are assumed to exist, as freyd's power allegory
    has `Λ` total. -/
theorem lam_star {A : Obj} (R : _root_.Rel A.El A.El)
    (h : preludeLean.dom (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) = 𝟙 A.El) :
    lamDen (prelude.star.rel (𝟙 A.El) R) ≫ elemsDen° =
      Core.Rel.rpair (lamDen (𝟙 A.El) ≫ elemsDen°)
        (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) ≫ prelude.cup.rel (X0 := A) :=
  calc lamDen (prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°
    -- (6.7) R∗ = 𝟙 ∪ R R∗
    _ = lamDen (𝟙 A.El ⊔ R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen° :=
        congrArg (fun X => lamDen X ≫ elemsDen°) (show prelude.star.rel (𝟙 A.El) R = 𝟙 A.El ⊔ R ≫
          prelude.star.rel (𝟙 A.El) R by simpa only [rel_den, rel_hom] using (preludeLean.starFix R).symm)
    -- Λ(P ∪ Q) = ⟨ΛP, ΛQ⟩ ∪, both sets existing
    _ = Core.Rel.rpair (lamDen (𝟙 A.El) ≫ elemsDen°)
          (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) ≫ prelude.cup.rel (X0 := A) := by
        simpa only [rel_den, rel_hom] using preludeLean.lamUnion _ _ ((_root_.Rel.Lang.dom_pair _).symm.trans
          ((Rel.Lang.lamSet_dom _).2 fun a => ⟨[a], fun c (e : a = c) => e ▸ List.mem_singleton_self a⟩))
          ((_root_.Rel.Lang.dom_pair _).symm.trans h)

end Rel.Lang
