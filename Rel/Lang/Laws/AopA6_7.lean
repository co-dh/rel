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

open Rel.Programs Rel.Programs.prelude

/-- `star(𝟙, R)` of the prelude is Core's `R∗` (`kstar_def`): its body `μX : 𝟙 (𝟙 ∪ R X)` with the seed's
    `𝟙 ≫` dropped (`id_comp`). -/
theorem prelude_star_eq {A : Obj} (R : _root_.Rel A.El A.El) : prelude.star.rel (𝟙 A.El) R = R∗ :=
  (congrArg mu (funext fun _ => Relation.eq_comp)).trans (kstar_def R).symm

/-- `cup` of the prelude is the graph of `∪` on finite sets: its body's den is `Tm.cupBody_eq`. -/
theorem prelude_cup_eq {B : Obj} :
    prelude.cup.rel (X0 := B) = graph (fun p : (Obj.set B).El × (Obj.set B).El => ((p.1 : Finset B.El) ∪ p.2 : Finset B.El)) :=
  (prelude.cup.den (X0 := B) fun _ _ _ => ⊥).symm.trans (Tm.cupBody_eq _)

/-- companion `closure-tails` (p.158), freyd `Λ_star` (06-recursive.typ:540): `Λ(R∗) = ⟨Λ𝟙, Λ(R R∗)⟩ ∪`, Core's
    `lam_kstar` on finite sets. `Λ` is partial (a set must be a finite sorted list), so the sets of `R R∗` are assumed to
    exist, as freyd's power allegory has `Λ` total. -/
theorem lam_star {A : Obj} (R : _root_.Rel A.El A.El)
    (h : preludeLean.dom (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) = 𝟙 A.El) :
    lamDen (prelude.star.rel (𝟙 A.El) R) ≫ elemsDen° =
      Core.Rel.rpair (lamDen (𝟙 A.El) ≫ elemsDen°)
        (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) ≫ prelude.cup.rel (X0 := A) :=
  calc lamDen (prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°
    -- (6.7) R∗ = 𝟙 ∪ R R∗
    _ = lamDen (𝟙 A.El ⊔ R ≫ R∗) ≫ elemsDen° :=
        congrArg (fun X => lamDen X ≫ elemsDen°) ((prelude_star_eq R).trans one_add_mul_kstar.symm)
    -- (8.3.2c) Λ(P ∪ Q) = ⟨ΛP, ΛQ⟩ ∪, both sets existing
    _ = Core.Rel.rpair (lamDen (𝟙 A.El) ≫ elemsDen°) (lamDen (R ≫ R∗) ≫ elemsDen°) ≫
          graph (fun p : (Obj.set A).El × (Obj.set A).El => ((p.1 : Finset A.El) ∪ p.2 : Finset A.El)) :=
        lamSet_sup _ _ (Tm.setLam_den (fun _ _ _ => ⊥) (Tm.id (A := A)) ▸ Tm.entire_of_dom (Tm.dom_lam_id_den _))
          (prelude_star_eq R ▸ entire_of_dom_eq ((preludeLean.domDef' _).symm.trans h))
    _ = Core.Rel.rpair (lamDen (𝟙 A.El) ≫ elemsDen°)
          (lamDen (R ≫ prelude.star.rel (𝟙 A.El) R) ≫ elemsDen°) ≫ prelude.cup.rel (X0 := A) := by
        rw [prelude_star_eq, prelude_cup_eq]

end Rel.Lang
