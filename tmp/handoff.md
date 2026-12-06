# LEAN-FLOAT handoff
Build: `ELAN_HOME=/data/tmp/elan CAP_JOB=float CAP_MEM_MB=64000 /home/dh/.local/bin/cap lake -d <wt> build RelCore
RelKernel RelRun Rel`; cap writes the log to /data/tmp/job/float.log (not the redirect). Wait with `cap -w float`.
Single file: `LEAN_PATH=<wt>/.lake/build/lib/lean CAP_MEM_MB=40000 ELAN_HOME=/data/tmp/elan /home/dh/.local/bin/cap
/data/tmp/elan/toolchains/leanprover--lean4---v4.33.0/bin/lean <file> > log 2>&1`.
NEWEST: PermConv, RepForestShape, RepCataStep green as single files (the three failures of the 646/652 build).
Fix kinds added: `simp … Except.ok.injEq at h; subst h` → `cases h`; a `ValsB.WFOn` goal on `(f.sum g).app` →
`change ValsB.WFOn (A := .sum _ _) _ _` before the simp; a `throw` in a hypothesis → simp with `throw, throwThe,
MonadExceptOf.throw`; `simp [.., comp_assoc]` no longer rewrites → `erw [Core.Rel.comp_assoc]; rfl`.
Green since: RepCataDen, RepCataLink, RepTreeMap, RepCataFn, RepCataSound, RepAlphaConv (full build reaches GenSound).
GenSound: under cap 64000 lean aborts "failed to create thread" (exit 134); check it with CAP_MEM_MB=400000 (peak
RSS ~1.3 GB) or lean `--tstack=100000`. Line 140's unit bind after the cycle guard is deleted. Remaining errors:
the 18 `split at hv` on `(Codes.at ..).bind ..` (rowOK_cmpRel 850, rowOK_loop 883, …) fail: split makes both
cases but cannot rewrite the `dite` (Decidable instance under `Option.bind`); `revert hv; split` fails the same way.
Next try per site: `by_cases he : X = _ ∧ Y = _`, `erw [dif_neg he] at hv`/`erw [dif_pos ⟨rfl, rfl⟩] at hv` after
subst. 868:68 (14×) `simp [runE, cmpRel, getD_cons_zero] at h` leaves a `match` on `getD 0`; the 895/982/1004
`split at hss` on `CodesRep` fail the same way.
Next: fix GenSound, rerun the full build, fix in report order. Delete this file in the final green commit.
