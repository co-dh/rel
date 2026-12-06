# LEAN-FLOAT handoff
Build: `ELAN_HOME=/data/tmp/elan CAP_JOB=float CAP_MEM_MB=64000 /home/dh/.local/bin/cap lake -d <wt> build RelCore
RelKernel RelRun Rel`; cap writes the log to /data/tmp/job/float.log (not the redirect). Wait with `cap -w float`.
Single file: `LEAN_PATH=<wt>/.lake/build/lib/lean CAP_MEM_MB=40000 ELAN_HOME=/data/tmp/elan /home/dh/.local/bin/cap
/data/tmp/elan/toolchains/leanprover--lean4---v4.33.0/bin/lean <file> > log 2>&1`.
NEWEST: PermConv, RepForestShape, RepCataStep green as single files (the three failures of the 646/652 build).
Fix kinds added: `simp … Except.ok.injEq at h; subst h` → `cases h`; a `ValsB.WFOn` goal on `(f.sum g).app` →
`change ValsB.WFOn (A := .sum _ _) _ _` before the simp; a `throw` in a hypothesis → simp with `throw, throwThe,
MonadExceptOf.throw`; `simp [.., comp_assoc]` no longer rewrites → `erw [Core.Rel.comp_assoc]; rfl`.
Next: rerun the full build, fix in report order. Delete this file in the final green commit.
