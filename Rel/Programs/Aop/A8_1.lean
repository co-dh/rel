module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §8.1 (`AOP/A8_1.lean`, thinning), as Lean declarations

The laws of `thin` are the generic ones of `Rel.Core.DivisionAllegory` (`thin_comp_le`, `recip_comp_thin_le`,
`thin_mono`, `id_le_thin`), of which this `thin` is the instance at `RelObj`, `E = ∋`; `recip_comp_Λ_le_recip_eps` is
`Rel.Core.PowerAllegory.comp_Λ_recip_le_recip_eps`. Not ported: `singletonMap_comp_eps` (00-laws.typ:442, `τ ≫ ∋ = 𝟙`) is
`Λ_eps_eq` at `R = 𝟙`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- freyd `thinRel Q`: `thin(Q) = (∋/∋) ∩ (∋° \ (Q° ∋°))`, the sublists each of whose dropped members is `Q`-below a
kept one: the generic `Rel.Core.DivisionAllegory.thin` at `RelObj`, `E = ∋`. -/
def thin (Q : A ⟶ A) : A.L ⟶ A.L :=
  Rel.Core.DivisionAllegory.thin (C := Rel.Core.RelObj) (X := .of A.El) (Y := .of A.L.El) ∋ Q

end Rel.Programs.Aop