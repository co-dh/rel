# LEAN-FLOAT handoff
Build: `ELAN_HOME=/data/tmp/elan CAP_JOB=float CAP_MEM_MB=64000 /home/dh/.local/bin/cap lake -d <wt> build RelCore
RelKernel RelRun Rel`; cap writes the log to /data/tmp/job/float.log (not the redirect). Wait with `cap -w float`.
Single file: `LEAN_PATH=<wt>/.lake/build/lib/lean CAP_MEM_MB=40000 ELAN_HOME=/data/tmp/elan /home/dh/.local/bin/cap
/data/tmp/elan/toolchains/leanprover--lean4---v4.33.0/bin/lean <file> > log 2>&1`.
NEWEST: green through RepSums, RepLevels, FoldUP, StarLinear, Power, RepWhere, PreludeRows, DfnLaw, GenKFold, RepCast.
Extra fix kinds: `rw [dif_pos ⟨rfl, rfl⟩]` → `erw`; a `split` on an `if` whose instance went stale → `simp (disch :=
omega) only [if_pos, if_neg]`; `iterate k` bind steps after a guard → `k-1`. Rerun the full build for the next errors.
OLDER: GenKBits green (cb5e357). Full build reached 428/652; failures were GenKFix 37, GenKHylo 66, GenKFold (16 sites),
RepCast 365/444/668. All edited in the WIP commit, not yet rechecked: unit binds after an `if … then throw|return`
dropped (GenKHylo 66, GenKFold 58 and 984, GenKFix 37 `pure_bind`), `rw [foldDen_*|foldrDen_*]` → `erw`,
`rw [if_neg]` → `erw [if_neg]` (instance `Op.i … decLt` vs `toInt64 <`), dropped no-progress simp/dsimp.
Next: rerun the full build, fix in report order. Delete this file in the final green commit.
