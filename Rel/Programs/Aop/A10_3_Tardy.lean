import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §10.3 (`AOP/A10_3_Tardy.lean`) as Lean declarations

Not restated: `pickBranchLe` (if `P ⊑ H` then `P Y ⊑ H Y`) is `Core.Rel.comp_mono h le_rfl`.
Not ported: `R_eq` (a syntactic identity, and `cost` needs signed arithmetic); `bagify_cata`,
`penalty_eq_bagPenalty` (`Bag Job` is a quotient rel has no object for); `cost_alg_bmax`, `cost_alg_k`, `k_mono`,
`tardy_mono`, `tardy_tail` (subtraction, multiplication and maximum on signed integers, `F.map` of a relator);
`tardy_branch` (`est_arm₂_le` over `F Unit Job` with `Bag Job`); `run_cands`, `run_chosen`, `run_sched`,
`run_cost` (negative penalties no unsigned `obj` holds). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C : Obj}

/-- Freyd.Alg.RelSet.Tardy.gFn_inl (10-greedy.typ:339, `g ≜ [zero, penalty]`): `inl [Z, P] = Z`. -/
theorem gInl (Z : A ⟶ C) (P : B ⟶ C) : inl ≫ [Z, P] = Z :=
  calc inl ≫ [Z, P] = Z := by rel_step [inl, junc] (Core.Rel.inl_junc Z P)

end Rel.Programs.Aop
