import Rel.Lang.Laws.AopA7_7_TakeWhile

/-! # Laws of freyd `AOP/A7_5_Van.lean` (B&dM §7.5, the security van), at the list datatype

The laws `Rel/Programs/Aop/A7_5_Van.lean` cites: each reads list cells (`x :: xs`, `xs ⧺ []`), which no relation law of
`Rel.Prog` names, so each is proved pointwise. -/

namespace Rel.Prog
open Rel.Prelude

variable {A : Obj}

/-- the head of `x :: xs` is `x`, as a bound on `cons`: `cons ⊑ π₁ at(0)°` (`consAt` read through the converse) -/
@[rel law] theorem consLeAt : (cons : A × A.L ⟶ A.L) ≤ π₁ ≫ («at» 0)° := by
  rintro ⟨x, xs⟩ _ rfl
  exact ⟨x, rfl, by simp [«at»]⟩

/-- `prefix` is reflexive, `xs = xs ⧺ []`: `𝟙 ⊑ prefix` -/
@[rel law] theorem idLePrefix : (𝟙 : A.L ⟶ A.L) ≤ «prefix» := by
  rintro xs _ rfl
  exact (prefix_iff xs xs).2 (List.prefix_refl xs)

end Rel.Prog
