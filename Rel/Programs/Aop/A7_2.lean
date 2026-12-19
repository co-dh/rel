module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §7.2 (`AOP/A7_2.lean`, the greedy theorem), as Lean declarations

Not ported:
- greedy (07-optimisation.typ:360), distributes_of_pres (331): their proofs are list inductions over `estDen`
  (`Rel.Lang.greedyLe_den`, `Rel.Lang.distributesOfPres_core`); a point-free law needs a bridge from the prelude's
  `est` body to `estDen` and fold-level laws of `est` that Laws/Prog does not have yet.
- pres_of_distributes (333): its proof builds the list of two-element sets `[{ys'[t], ys[t]}]`, element-wise.
- mon_thm71_step2..4, pres_iff_conj, pres_iff_distributes, pres_recip_iff: `↔` between two inequations at an
  arbitrary relator.
- graph_conj_le_iff_monotone, graph_pres_iff_conj, existsImage_apply, powrel_reading_*, powerRel_reading,
  plus_distributes_le, powerRel_comp_est: element quantifiers or the RelSet model, no relation statement. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {B C : Obj}

/-- companion §7.2.2 Theorem 7.1 (p.52), the first conjunct's left side: an extreme element is a member, carried
through the list relator and postcomposed with `f`. -/
theorem fmapEstCompLeFmapEpsComp (f : B.L ⟶ C) (Q : B ⟶ B) : L (est Q) ≫ f ≤ L (elems ≫ ∋) ≫ f :=
  calc L (est Q) ≫ f = L ((elems ≫ ∋) ⊓ ((Q ⊔ 𝟙) / (elems ≫ ∋))°) ≫ f := by rel_step [est] rfl
    _ ≤ L (elems ≫ ∋) ≫ f := by
        rel_step [L] (Core.listRelator.map_mono (inf_le_left (a := elems ≫ ∋) (b := ((Q ⊔ 𝟙) / (elems ≫ ∋))°)))

end Rel.Programs.Aop
