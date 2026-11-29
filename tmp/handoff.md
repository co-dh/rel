# PLAN-THM-E12-c handoff
Done (committed, `lake build Rel.Lang.PlanSpecCompSel` green): plan step (87cf7e1); Runs.iteT_of_block / Runs.ite_of_block (PlanSpecBlocks);
BranchRuns.block, Pushes.compFromWithB, Runs.compFromWithB (PlanSpecCompSel.lean top); Grows/Typed/Runs of leWB and bitsWinB (PlanSpecBitsWin.lean end).

Left: `compSelB_builds : CompSelSpec A B C Tot bits` (PlanSpecCompSel.lean, after CompSelSpec/SSpec).
Plan: funT2_builds over the compSelB body; groupsB_builds; prefixB_builds; add/div/ltB_builds for `big`;
andB step (big true: Builds.ite_true + codeB_builds x2 + bitsWinB_builds; false: Builds.ite_false);
final iteT_true_builds (PlanSpecCross:419) with compBitsB_builds (PlanSpecBits:748) + BranchRuns.compGroupsT,
or iteT_false_builds (:444) with compGroupsT_builds (PlanSpecBlocks:1589), compFromWithB_builds (:3091), BranchRuns.compBitsB.
Template: ldivSel_builds in PlanSpecDiv.lean 297-372.
Tot = CompPre /\ forall T', CompPost /\ CompBitsPre /\ kernel premises of compFromWithB_builds (h63 as a premise, not proved).
Build logs: cap writes to /data/tmp/job/<name>.log. Not run: make pointfree listban axioms.
