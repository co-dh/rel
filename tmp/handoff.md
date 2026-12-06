# LEAN-FLOAT handoff
Build: `ELAN_HOME=/data/tmp/elan CAP_JOB=float CAP_MEM_MB=400000 /home/dh/.local/bin/cap lake -d <wt> build RelCore
RelKernel RelRun Rel`; cap writes the log to /data/tmp/job/float.log (not the redirect). Wait with `cap -w float`.
CAP_MEM_MB is `ulimit -v` (address space, not RSS): lean's thread stacks reserve address space, so GenSound needs
400000 though its peak RSS is ~1.8 GB.
Green: GenSound (bbb461b), Programs/Prelude (`public meta import Rel.Lang.GenSound`: `rel_program` evalExprs
`Tm.shareOK`, which v4.33 runs only from a meta import).
GenSound fix kinds: a `Codes.at` dite → `dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
Option.getD_some, List.getElem?_nil, Option.getD_none] at hv` (getD_cons_zero is no longer rfl), then `simp only
[Codes.at, List.getElem?_cons_zero, Option.bind_eq_some_iff, Option.dite_none_right_eq_some, Option.some.injEq] at
hv; obtain ⟨_, ⟨⟨h1, h2⟩, h3⟩, hv⟩ := hv; subst h3; revert hv; subst h1 h2; intro hv`; a `Sem.one` dite →
`erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]` instead of `split` + absurd branch.
Left (last full build, 73 error lines): PreludePrefix PreludeSuffix PreludeSetify PreludeInits PreludeConcat
PreludeTails PreludeDfn PreludeLoop PreludeTakewhile PreludeFilter, Programs.Aop.A6_TreeTip, Programs.Aop.A2_6,
Lang.Laws.AopA6_3. First: PreludePrefix.lean:28:33 `rw [dif_pos ⟨rfl, rfl⟩]` "Did not find an occurrence of the
pattern dite ?m ?m ?m" on `if h : (RowCode.prefix.ty [B]).fst = B.arr ∧ … then …` → apply the erw form above.
Next: fix those, rerun the full build, fix in report order. Delete this file in the final green commit.
