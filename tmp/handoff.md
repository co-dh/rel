# GEN-C5e handoff

Done (commits on worktree-agent-a8e6a4520e96dca99, base 4974659):
- b9cf984  le_Λ_comp_est_iff / le_lam_comp_thin_iff split into le_Λ_comp_est / le_lam_comp_thin; thin-83, thin-84.
- af06ebc  id_le_lam_comp_recip_lam, est_eq_thin_comp_est, recip_comp_lam_le_powerRel, recip_comp_le_id_of_mem,
           powerRel_eq_existsImage.
- 6e6e5b5  corefl_comp_lam, ran_lam_junc_recip_inl; recip_comp_le_id_of_mem on two inclusions; @[reassoc] corefl_comp_self.
- 1f1b4f7  lam_sup.
- Builds: Rel.Core.Initial Rel.Core.Power Rel.Lang.Laws.Prog Rel.Lang.Laws.AopA10_1 A7_7_TakeWhile A7_7_Filter rc=0.
- make noreduce listban pointfree axioms relcore rc=0.

Left (relcore-allow.txt still lists them): Membership.map_est_comp_est_le, powerRel_inl_thin, powerRel_inl_est,
lam_sup_comp_est, dp_disjoint, dp_disjoint_branch, powerRel_comp, powerRel_id.

Anchor for Membership.map_est_comp_est_le: a one-calc version fails where a ≤ law (M.lax at E°, E° ≤ (S⊔𝟙)/∋) has to
act at a head position X ≫ (Y ≫ …); it needs _assoc forms of those laws. Table: /data/tmp/sd-port/GEN-C5e.tsv.
