import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA5_7_ListBeads

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program aopA5_7_ListBeads where
    -- list(R) is F(R); the prelude's `prefix` row is freyd's `prefix`. A parameter relation R : α ⟶ β (as freyd's R)
    theorem prefixLaxNatural(R : A ⟶ B) : list(R) prefix ⊑ prefix list(R) by Rel.Lang.Tm.prefixLaxNatural_den  -- Freyd.Alg.RelSet.ListRel.prefix_lax_natural, 07-optimisation.typ:512

    -- the same statement as the lax natural transformation `prefix : F ⇝ F` (P4 = J); it reads as the theorem
    -- `prefixLax(R : α ⟶ β) : F(R) prefix ⊑ prefix F(R)`, certified by the one lemma
    prefix : list ⇝ list by Rel.Lang.Tm.prefixLaxNatural_den

-- not ported: prefix_not_strict (07-optimisation.typ:513): a negative existential (∃ R, ¬ (list(R) prefix ⊑ …)), not an equation or inclusion of relations

end Rel.Programs
