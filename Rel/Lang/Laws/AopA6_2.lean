module

public import Rel.Lang.Laws.AopA10_4_Tex

@[expose] public section

/-! # List-fold helpers of freyd §6.2 `AOP/A6_2.lean` on the concrete core

The fixed-point laws (6.2)-(6.5) at the list fold are the calcs `Rel.Prog.foldLe`, `leFold`, `foldLFusion` and
`compLeFold` (`Rel/Lang/Laws/Prog.lean`); here stay the induction principle and the seed reading their pointwise users
need. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- Induction on the last element, the shape `foldDen_snoc` unfolds. -/
theorem snocInd {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ L x, P L → P (L ++ [x])) (xs : List α) : P xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = l
  induction l with
  | nil => exact nil
  | cons x l ih => simpa using snoc _ x ih

/-- A seed `ran e`: some `a` reaches `w` iff `w` is an image of `e`. -/
theorem ranSeed_iff {A B : Obj} (ρ : Val) (e : Tm A B) (w : Obj.El B) :
    (∃ a, (Tm.ran e).den ρ a w) ↔ ∃ m, e.den ρ m w :=
  ⟨fun ⟨a, ha⟩ => by obtain ⟨rfl, m, hm⟩ := (ranArg_den ρ e a w).1 ha; exact ⟨m, hm⟩,
   fun ⟨m, hm⟩ => ⟨w, (ranArg_den ρ e w w).2 ⟨rfl, m, hm⟩⟩⟩

end Rel.Lang
