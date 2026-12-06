# MATHLIB-DEDUP M1a handoff (branch mathlib-dedup, last commit dc371d0 WIP 3, build NOT green)

Done:
- Rel/Core/Rel.lean on Mathlib Rel (root abbrev, from Mathlib.Basic.Rel), ops are abbrevs (comp := Relation.Comp,
  recip := flip, id := @Eq, inter/union/diff/zero/top/le on the lattice); le_iff := Iff.rfl; RelCore builds.
- scoped `∩`/`∪` need `(priority := high)`, else the Inter/Union class notation wins and fails (no instance).
- All other Rel/Core files build unchanged.
- Sweep outside Rel/Core: `Core.Rel`/`Rel.Core.Rel` in type position -> `_root_.Rel` (in `namespace Rel.*`, plain `Rel`
  resolves to the runtime `inductive Rel.Rel` of Rel/Run/Lang/Lazy.lean). `open ... Rel.Core.Rel hiding ...` lines kept.
- Proof repairs: simp-only lists got `Function.flip_def` after `Core.Rel.recip`, `Relation.Comp` after
  `Core.Rel.comp`, `Pi.inf_apply, inf_Prop_eq` after `Core.Rel.inter`, `Pi.sup_apply, sup_Prop_eq` after
  `Core.Rel.union` (the abbrev unfolds one level only; `simp only [Core.Rel.diff]` leaves `\` on Prop, no lemma found).
  Done in Den, ConvSpec, Relator, and flip_def in 54 files. Hand fixes in Den, GenKFold (mergeStep case), Map, RepMerge.

Left (from /data/tmp/MATHLIB-DEDUP/m1-build.log, last full build; downstream of these not yet built):
- Rel/Lang/DfnLaw.lean: 20 errors (52:51 No goals; 119:27 rcases on Tm.den ρ u₀ b w; 122; 380:29 `.rpair` field
  notation on a Rel value; 475:23 Unknown identifier hk ...). Recipe: dot-notation `R.le/.rpair` on a Rel value no
  longer works (Function.*): write `Core.Rel.rpair R S` / `R ≤ S`.
- Rel/Lang/CataOfDen.lean 5, Laws/AopA8_4_Knapsack.lean:18:6 (rw [Core.Rel.le_iff-style] pattern `?m ⊑ ?m` not found
  because the goal is now `≤`: use `show _ ≫ _ ≤ _`/`Core.Rel.le_iff.2`), Laws/FoldUP 1, Laws/PMap 2, RepWhere.lean
  167:52 and 193:44 (No goals: remove the trailing tactic).
- "No goals" errors after `rw [...]; exact Core.Rel.le_refl _` mean rw closed the goal with rfl: delete the exact.
- Core.Rel.diff pattern: `(R \ S) a b` is not rewritten by diff_apply (unused simp arg); use the iff proof by hand.
