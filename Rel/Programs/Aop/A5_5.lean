module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Catamorphism laws of freyd §5.5 (`AOP/A5_5.lean`) at the list datatype, as Lean declarations

freyd's `InitialAlgebra F` is the left-fold list, `α = [nil, snoc]`, its catamorphism `⦇R⦈` the prelude's `⦇e, S⦈`.
Not ported: `relCata_UP` (an iff; its halves are the prelude's `foldUP` and `foldCancel` below);
`InitialAlgebra.cata_comm` (a class field, its list instance is `foldCancel`); `relCata_unfold` (`rfl` of freyd's
definition through `Λ`, which the language's fold does not use); `Λ_relCata` (needs a cata over power objects, no Rel
term); `recip_alpha_alpha` (`[nil, snoc]°[nil, snoc] = 𝟙` has `nil°nil` at an unconstrained source). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.relCata_cancel (02-categories.typ:42): the fold satisfies its own defining equation. -/
theorem foldCancel (e : Obj.one ⟶ B) (S : B × A ⟶ B) : ⦇e, S⦈ = nil° ≫ e ⊔ snoc° ≫ (⦇e, S⦈ × 𝟙) ≫ S := calc
  ⦇e, S⦈ = (Λ (⊥ : Obj.one ⟶ A) ≫ elems)° ≫ e ⊔ Row.snoc° ≫ (⦇e, S⦈ × 𝟙) ≫ S := foldLCancel e S
  _ = nil° ≫ e ⊔ snoc° ≫ (⦇e, S⦈ × 𝟙) ≫ S := by rel_step [nil, snoc, cat] (snocRow (A := A))

end Rel.Programs.Aop
