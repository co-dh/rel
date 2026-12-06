# LEAN-FLOAT v4.36: ListFix after the Core.Rel abbrev

Done (f43dd95): `denSimp`'s discharger (Rel/Run/Lang/Embed.lean:461-465) returns `Eq.refl a` typed as the goal `p`
(`mkExpectedTypeHint`). Simp assigns a discharged hypothesis at reducible transparency since 4.33, so `a = a` did not
fill `d = domRow` and `Tm.prodUni_dom_comp_den` never fired on a citation's guarded product `A×B`.
Rel.Programs.ListFix, Rel.Lang.Laws.* green; Rel.Lang.TestFixObj green.

Left: Rel.Programs.Cylinder and Rel.Programs.CylinderList (importers of AllPrograms) fail with
"Tactic `simp` failed with a nested error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000)".
- Cylinder: the theorem `fusion` (Cylinder.lean:121-149) alone; every one of its 13 steps passes alone.
- fusion costs 500k-1M heartbeats on v4.36 (passes at 1M, fails at 500k) vs 100k-200k on master/v4.28.
- Steps s3 (`movesLax(est(R))`) and s8 (`prodComp(moves trans L(concat), L(est(R)))`) each exceed 60k on v4.36,
  pass at 20k on v4.28. s8 on v4.36: 10 simp runs of 175-475 ms; on v4.28: 6 runs of ~120 ms.
- Scratch: /data/tmp/lfloat/{CylE2,S_s3,S_s8,P_s8,PO_s8}.lean, split.sh (run one step alone at a budget).
- Next: find why denSimp/calcMatch's simp is 2-4x slower and runs more often per step on v4.36 (perf -g on P_s8; or
  compare the trace of `Meta.Tactic.simp` unify counts on P_s8 vs PO_s8).
