# LEAN-FLOAT handoff
Build: `ELAN_HOME=/data/tmp/elan CAP_JOB=float CAP_MEM_MB=64000 /home/dh/.local/bin/cap lake -d <wt> build RelCore
RelKernel RelRun Rel > /data/tmp/lfloat/build.log 2>&1`; full log /data/tmp/job/float.log (last: /data/tmp/lfloat/full19.log).
Green through RepWF, RepTabDiv, RepStruct, TableIO, RepTabComp, RepPack, AopA6_TreeTip (see git log).
In progress: Rel/RepCata.lean (WIP commit, not green). Single-file check log: /data/tmp/lfloat/repcata.log.
Open errors in RepCata (all one v4.33 cause: implicit arguments compared at `.implicit`, where `Obj.El`/`Lang.PF.app`
do not unfold, so simp's `injEq`/rw/`rfl` miss):
- 720: prod case of `rollGo_row` after `cases h`: unsolved goal; probably `erw`/`rfl` on the joined row.
- 775/778/793/796: goal `(ValsB.ofOpt ⋯ x).row i = Sum.inl ()` (or `.inr u`) left by `simp [ValsB.row, sumRowOf, …]`;
  needs a row lemma for `ValsB.ofOpt` (Rel.Run.Core:914) or `erw` through `ValsB.view_ofOpt` (Rel.RepCanon:368).
- 850/858: `rfl` fails on `(ValsB.ofGen ⋯ tag r₁ r₂).row i = Sum.inr …`; same, via `ValsB.view_ofGen`.
- 896/905: `rw` misses a pattern; try `erw` (rule as in RepTabDiv `lamDen_iff`).
Fix rules used so far (see commit messages): delete the `⟨_, -, h⟩` unit-bind step a v4.33 do-block no longer has;
`cases h` instead of `simp [Except.ok.injEq] at h; subst h`; `erw` where Core.Rel/Obj.El meet a function type;
`rfl` after simp for `x = x` differing in implicit types; `public meta import` for `#guard` targets.
After RepCata: rerun the full build and fix in report order; delete this file in the final commit.
