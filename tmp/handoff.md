# LEAN-FLOAT handoff
Build: `ELAN_HOME=/data/tmp/elan CAP_JOB=float CAP_MEM_MB=64000 /home/dh/.local/bin/cap lake -d <wt> build RelCore
RelKernel RelRun Rel`; log /data/tmp/job/float.log. Single file: `LEAN_PATH=<wt>/.lake/build/lib/lean CAP_MEM_MB=40000
cap /data/tmp/elan/toolchains/leanprover--lean4---v4.33.0/bin/lean <file>`.
Green: everything through RepCata (506b107). Full build at 08:07 failed only in Rel/RepMerge and Rel/RepAlpha.
In progress: RepMerge (WIP: unit-bind steps after `if … then throw`/`return` removed, `simpa` → `simp at e; exact e`
for Arr.enc vs ColB.enc, a no-progress `dsimp only` removed). Not yet re-checked.
Left: RepAlpha errors at 33, 51-96 (unsolved goals, `simp` no progress), 211-263 (`unfold optEl` fails); then rerun.
Fix rules: no unit bind after a guard; `cases h` for `Except.ok` injection; `erw` where an implicit Obj is a
`PF.app`/`Obj.El`; `exact k _ _` / `exact e` where simp leaves a goal differing only in implicit types.
