# run-plan O-classes handoff (checkpoint)
Done: switched build of the 8 O modules (set_option rel_compile.plan true, uncommitted); first errors read.
Findings (also in /data/tmp/run-plan/lessons.md, lines "O:"):
- FoldBase: build adds the object's universe around plus; plan does not -> source universe (owner G).
- TestAsc: iasc inlined (class P), set-equal, row order differs.
- TestGenericN, TestGenericNum spc/s0c: demand on inlined length/sum/agg (P/T).
- FixObj: planRun object check PF.one vs PF.const one (O3, mine).
- TestFloatArith: plan's prim max at u8/i8/date/datetime has no value verb; build used the ≤ form (O2, mine).
- Chess: demand on ⊤ (to classify).
Left: O3 fix in RelCompile planRun; O2 fix where prim max runs; FoldBase source; Chess classify; importers.
Anchors: Rel/Lang/RelCompile.lean planRun (~1582); /data/tmp/run-plan/o-diff.txt (REL_PLAN_DIFF of b2).
