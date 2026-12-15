import Rel.Programs.Prelude
import Rel.Lang.PreludeStar
import Rel.Programs.Prelude.SourceLean
import Rel.Lang.Laws.Prog

/-! # Closure rows of freyd §6.7 (`AOP/A6_7.lean`) on plain relations: `θ` and `Λ(R∗)`

`R∗` is Mathlib's `kstar` (`Rel.Core.Rel.kstar_def`); its laws (6.7a–d) are Mathlib's, cited in
`Rel/Programs/Aop/A6_7.lean`; `θ` (B&dM (6.9)) and its laws are `Rel.Core.Rel.theta` in `Rel/Core/Fix.lean`. `Λ(R∗)`
carries a domain premise because `Λ` is partial; the total law on sets is `Rel.Core.Rel.lam_kstar`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel Computability
open Rel.Core.Rel hiding inl inr junc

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
