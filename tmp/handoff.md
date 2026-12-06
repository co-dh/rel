# LEAN-FLOAT handoff
Build: `ELAN_HOME=/data/tmp/elan CAP_JOB=float CAP_MEM_MB=64000 /home/dh/.local/bin/cap lake -d <wt> build RelCore
RelKernel RelRun Rel`; log /data/tmp/job/float.log. Single file (deps already built in this worktree's .lake):
`LEAN_PATH=<wt>/.lake/build/lib/lean CAP_MEM_MB=40000 /home/dh/.local/bin/cap
/data/tmp/elan/toolchains/leanprover--lean4---v4.33.0/bin/lean <file> > log 2>&1` (16000 MB aborts: thread create).
NOW (supersedes the lines below): green through RepAlpha, RepBits, RepWFOps, GenKSpec, CataOfDen. Full build reaches
391/652 and fails only in Rel/Lang/GenKBits.lean (log copy /data/tmp/lfloat/full.log): 232:6 `dsimp` made no
progress (drop it); 429:8, 589:6, 1698:8 `rw [Except.bind_eq_ok']` finds no bind, target already `pure (…) = .ok (…)`:
v4.33 lost the unit bind after a guard, so delete that step (rule a) and close by `cases h`. ~260 modules unseen.
OLD: Green: RepCata (built in-tree by lake), RepMerge (single-file check). Full build at 08:07 failed only in RepMerge and
RepAlpha; 418/652 attempted, so modules importing RepAlpha are not yet seen.
In progress: Rel/RepAlpha.lean (WIP commit). Fixed through line ~330 except: 260 (unsolved goals, opt branch of
`unroll_spec` sum case after `erw [Lang.PF.shOf_optEl]` / `cases v <;> cases e`), 329 (`erw [Lang.PF.shOf_optEl]`
finds no pattern; probably drop it and close by `unfold Lang.PF.optEl` as in the next lines). Still open, untouched:
624 (rw no pattern); 927/930/931 (unsolved), 937/939 (omega) — these surfaced after the `subst h` sites
(873/917/920/923/935/999/1017) became `cases h`; 950/951/1000/1002/1007/1009 (WFOn of ofOpt: `erw [ValsB.WFOn,
ValsB.view_ofOpt]` or `erw … at h`); 1022/1024 (simp no progress); 967/1107/1135 (rw no pattern: try `erw`).
Latest single-file log: /data/tmp/lfloat/alpha.log.
Fix map used: `simp only [ValsB.row|ValsB.WFOn, ValsB.view_ofX, sumRowOf|sumWFOf]` → `erw [ValsB.row|WFOn,
ValsB.view_ofX|hv]; simp only [sumRowOf|sumWFOf]`; prod row → `Prod.ext` or trailing `rfl`; `And.rec` left by
`simp [k]` → `erw [k]` / `exact k _ _`; cross cases `Sum.inl = Sum.inr` → `try (cases he; done)`; unit bind after an
if-guard: delete its `obtain ⟨-, -, h⟩` step.
After RepAlpha: rerun the full build and fix in report order; delete this file in the final green commit.
