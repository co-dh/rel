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
-- the order of an object (`Rel.Lang.Obj.instLinearOrder`) and implication `⇨` are Mathlib's: `cor (· < ·)`, `R ⇨ S`
attribute [rel law] LT.lt LE.le GT.gt GE.ge HImp.himp
attribute [rel law] Core.Rel.modular Core.Rel.comp_mono Core.Rel.recip_mono Core.Rel.galois_rdiv Core.Rel.union_comp
  Core.Rel.mu_fix Core.Rel.mu_le Core.Rel.starLinear
-- dom's laws (Freyd §2.13); `dom ⊣ (· ≫ ⊤)` on the coreflexives gives its order laws `monotone_l`, `l_bot`, `l_sup`
attribute [rel law] Core.Rel.galois_dom_top Core.Rel.dom_comp_le Core.Rel.dom_comp_self Core.Rel.dom_comp_dom
  Core.Rel.dom_eq_id_of_id_le

namespace Rel.Prog
variable {A B : Obj}

/-- The body `X ↦ S ∪ R X` of a linear recursion is monotone, so `Core.Rel.mu_fix` applies to it. -/
@[rel law] theorem linBodyMono (R : A ⟶ A) (S : A ⟶ B) : Monotone fun X : A ⟶ B => S ⊔ R ≫ X :=
  fun _ _ h => sup_le_sup le_rfl (Core.Rel.comp_mono le_rfl h)

-- the fields of `Core.Relator`, so a calc step may cite `powerRelator.map_comp` and a body read `powerRelator.map`
attribute [rel law] Core.MonoRelator.map Core.MonoRelator.map_mono Core.Relator.toMonoRelator Core.Relator.map_id
  Core.Relator.map_comp Core.Relator.map_recip

/-- The power relator on `Obj` (Egli–Milner): `P(S)` relates two sets when each member of the target has an
    `S`-preimage in the source, and each of the source an `S`-image in the target. Its laws are `Rel.Lang.pDen`'s (the
    same body, associated the other way). -/
@[rel law] def powerRelator : Core.Relator Obj.El where
  F A := A.P
  map S := (elems ≫ «∋» ≫ S) / (elems ≫ «∋») ⊓ ((elems ≫ «∋» ≫ S°) / (elems ≫ «∋»))°
  map_mono h := by
    have h' := Rel.Lang.pDen_mono h
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h'
    exact h'
  map_id A := by
    have h := Rel.Lang.pDen_id (A := A)
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h
  map_comp R S := by
    have h := Rel.Lang.pDen_comp R S
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h.symm
  map_recip R := by
    have h := Rel.Lang.pDen_recip R
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h

-- the fields of `Core.BiRelator`, so a calc step may cite `sumRelator.map_comp` and a body read `sumRelator.map`
attribute [rel law] Core.BiRelator.map Core.BiRelator.map_mono Core.BiRelator.map_id Core.BiRelator.map_comp
  Core.BiRelator.map_recip

/-- The sum relator on `Obj`: `R ⊕ S = [R inl, S inr]`, `Sum.LiftRel R S` on the carriers
    (`Core.Rel.junc_inl_inr_eq_liftRel`), so its laws are `Core.BiRelator.sum`'s. -/
@[rel law] def sumRelator : Core.BiRelator Obj.El where
  F := Obj.sum
  map R S := junc (R ≫ inl) (S ≫ inr)
  map_mono h h' := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_mono h h'
  map_id A C := by simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_id A.El C.El
  map_comp R S R' S' := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_comp R S R' S'
  map_recip R S := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_recip R S

@[inherit_doc sumRelator] scoped[Rel.Prelude] infixr:30 " ⊕ " => Rel.Prog.sumRelator.map

end Rel.Prog
