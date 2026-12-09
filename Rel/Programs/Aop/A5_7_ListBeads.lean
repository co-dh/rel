import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_7_ListBeads

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA5_7_ListBeads where
    -- L(R) is F(R); the prelude's `prefix` row is freyd's `prefix`. A parameter relation R : α ⟶ β (as freyd's R)
    theorem prefixLaxNatural(R : A ⟶ B) : L(R) prefix ⊑ prefix L(R) by Rel.Lang.Tm.prefixLaxNatural_den  -- Freyd.Alg.RelSet.ListRel.prefix_lax_natural, 07-optimisation.typ:512
    lean theorem prefixLaxNatural' {A B : Obj} (R : _root_.Rel A.El B.El) :
        Rel.Lang.listRelator.map R ≫ «prefix» ≤ «prefix» ≫ Rel.Lang.listRelator.map R := by
      rintro xs w ⟨ys, hy, p, hp, hw⟩
      rw [← Rel.Lang.mapDen_eq_listRelator] at hy ⊢
      obtain ⟨v, ⟨t, ht⟩, hv⟩ := Rel.Lang.mapDen_prefix_lax R xs ys w hy ⟨p.2, by rw [hw, hp]⟩
      exact ⟨v, ⟨(v, t), ht.symm, rfl⟩, hv⟩

    -- the same statement as the lax natural transformation `prefix : F ⇝ F` (P4 = J); it reads as the theorem
    -- `prefixLax(R : α ⟶ β) : F(R) prefix ⊑ prefix F(R)`, certified by the one lemma
    prefix : L ⇝ L by Rel.Lang.Tm.prefixLaxNatural_den

-- not ported: prefix_not_strict (07-optimisation.typ:513): a negative existential (∃ R, ¬ (L(R) prefix ⊑ …)), not an equation or inclusion of relations

end Rel.Programs
