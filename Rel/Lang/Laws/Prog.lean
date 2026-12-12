import Rel.Lang.Hom
import Rel.Lang.RelAttr
import Rel.Lang.Laws.Power
/-! Laws the `Rel.Prelude` calc rows cite, stated on `A ⟶ B = Rel A.El B.El` in the words of `Rel.Lang.Hom`.
A Mathlib or `Rel.Core` lemma joins by `attribute [rel law]`; a missing one is its own point-free lemma here, outside
`Rel.Programs`, because a program module may not declare a law. -/
open Rel Rel.Prog

attribute [rel law] inf_comm inf_le_left inf_le_right le_sup_left le_sup_right inf_of_le_left le_antisymm
  Relation.comp_eq Relation.eq_comp Relation.comp_assoc Relation.flip_comp flip_flip inf_le_inf inf_le_inf_left
  sup_le_sup inf_idem le_rfl le_refl le_inf GaloisConnection.monotone_u
attribute [rel law] Core.Rel.modular Core.Rel.comp_mono Core.Rel.recip_mono Core.Rel.galois_rdiv Core.Rel.union_comp
  Core.Rel.mu_fix Core.Rel.mu_le Core.Rel.starLinear

namespace Rel.Prog
variable {A B : Obj}

/-- The body `X ↦ S ∪ R X` of a linear recursion is monotone, so `Core.Rel.mu_fix` applies to it. -/
@[rel law] theorem linBodyMono (R : A ⟶ A) (S : A ⟶ B) : Monotone fun X : A ⟶ B => S ⊔ R ≫ X :=
  fun _ _ h => sup_le_sup le_rfl (Core.Rel.comp_mono le_rfl h)

/-- The prelude's Egli-Milner relator `P(S)` unfolded (`Rel.Lang.pDen` up to association), so its laws can be stated
here, below `Rel.Prelude`, which defines `P` by this body. -/
local notation "𝒫" S:max => Core.Rel.rdiv (elems ≫ «∋» ≫ S) (elems ≫ «∋») ⊓ (Core.Rel.rdiv (elems ≫ «∋» ≫ S°) (elems ≫ «∋»))°

@[rel law] theorem egliComp {C : Obj} (R : A ⟶ B) (S : B ⟶ C) : 𝒫 (R ≫ S) = 𝒫 R ≫ 𝒫 S := by
  have h := Rel.Lang.pDen_comp R S
  simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
  exact h

@[rel law] theorem egliMono {R S : A ⟶ B} (h : R ≤ S) : 𝒫 R ≤ 𝒫 S := by
  have h' := Rel.Lang.pDen_mono h
  simp only [Rel.Lang.pDen, Relation.comp_assoc] at h'
  exact h'

@[rel law] theorem egliConv (R : A ⟶ B) : 𝒫 R° = (𝒫 R)° := by
  have h := Rel.Lang.pDen_recip R
  simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
  exact h

end Rel.Prog
