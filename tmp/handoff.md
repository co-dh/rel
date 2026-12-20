# DEN-S5c handoff

Branch worktree-agent-a84a2ca2c26c550ee. Base 0da1863 (DEN-S5b) + merge of DEN-LIFT 8c67552.

## Done
- Merge DEN-LIFT: conflicts only in #guard_msgs pins of 10 test modules; kept S5b's pins (diff vs 8c67552 is pins only).
- Census after the merge, before any switch (REL_PLAN_DIFF, /data/tmp/densteps/s5c-1.diff, build log
  /data/tmp/job/s5c-1.log, 71 modules): 443 same / 1152 rows, 222 "no s", rest DIFF (mostly build's prelude
  expansion and uni|id wraps vs plan's calls).
- Switch (WIP, red): Embed.define takes `run : Name → Expand.Read → MetaM Expand.Read`, applied to the read before
  certify/emit. #rel_compile passes: reifyAll (objects now from the read, no Expand.reread) then Reify.planRun, which
  replaces each closed definition x with n.x.s by `(n.x.s).plan` evaluated (top objects must agree, else an error
  naming x). A definition reify does not read keeps build's term (its reify error names it).

## Measured with run = gen (plan s)
Probe: REL_PLAN_DIFF=<file> now logs inside Reify.planRun (before emit), one row per closed definition under its full
name with build/plan shapes and `keys=` (plan term's demand); planDiff and its reread are deleted.
Run s5c-3 (/data/tmp/job/s5c-3.log, /data/tmp/densteps/s5c-3.diff), 876 definitions: 426 same as build, 220 differ
without demand, 114 differ and need keys (emit refuses: "needs keys"), 116 no s. 44 of 71 modules fail.
emit throws at the first failing definition of a program, so the run-time class below is a lower bound.
- needs keys, by cause (/data/tmp/densteps/s5c-3-keys.json, heuristic: a row in build's term missing from plan's):
  - row read through its Prelude definition (plan's rule L expands the call; build runs the row): nil, setify, cat,
    inits/tails, dom/ran, est, thinL, merge, snoc, ≤, < (≈70 definitions; selsort, quicksort, knapsack, blocks,
    fixpoints, tardy, paragraph, listsLifted, literals …). Some "ran"/"dom" rows are build's own expansion, recheck.
  - compiler `top id` with no universe (20): TestArcs.s, foldsLifted.δ, Arith r ds As, TestLiftDiv rdK ldK rdBody …
  - build's universe only (24): TestSum.jc, TestArcs uV uD, literals.lx, Arith euclid ten, TestLiftDiv.sdK, tardy.X …
- run-time "a leaf on demand ran with its domain unknown" (16 definitions seen): Rel.Lang.TestSymDiv.prog.byDef, Rel.Lang.TestFixCata.prog.y, Rel.Lang.Test.arithLifted.prog.fF, Rel.Programs.circuit.prog.I, Rel.Lang.Test.objVars.prog.a₁, Rel.Lang.TestUnbounded.prog.ps, Rel.Lang.Test.square.prog.z, Rel.Lang.Test.kernRows5.prog.i1, Rel.Lang.Test.kernT68.prog.f4, Rel.Lang.Test.kernT9.prog.l1, Rel.Programs.allBy.prog.outDiv, Rel.Programs.sudokuac.prog.s₀, Rel.Lang.TestDemand.prog.iasc, Rel.Lang.TestRelCompile.prog.leastL, Rel.Lang.TestAsc.prog.as, Rel.Programs.tex.prog.cands
- Failing modules (44): Rel.Lang.TestSymDiv Rel.Programs.Prefix Rel.Lang.TestFixCata Rel.Lang.TestSum Rel.Lang.TestArcs Rel.Lang.TestLPlus Rel.Lang.Test.ArithLifted Rel.Programs.Circuit Rel.Lang.TestFrameText Rel.Programs.Wumpus.Compile Rel.Lang.Test.ObjVars Rel.Lang.Test.ListsLifted Rel.Lang.TestUnbounded Rel.Lang.Test.Fixpoints Rel.Lang.Test.AC Rel.Lang.Test.Kern2 Rel.Lang.Test.FixTree Rel.Lang.Test.Literals Rel.Lang.Test.KernRows Rel.Lang.TestLiftDiv Rel.Lang.Test.Arith Rel.Lang.Test.Kern68 Rel.Lang.Test.FoldsLifted Rel.Lang.Test.Kern9 Rel.Programs.AllBy Rel.Programs.SudokuAC.Compile Rel.Lang.TestDemand Rel.Lang.TestTopProd Rel.Programs.Tardy Rel.Programs.JobShop Rel.Lang.TestRelCompile Rel.Lang.TestAsc Rel.Programs.Detab.Compile Rel.Programs.Knapsack.Compile Rel.Programs.Selsort Rel.Programs.FrameCalc.Compile Rel.Programs.Tex Rel.Programs.Paragraph.Compile Rel.Programs.Domino Rel.Programs.Edit.Compile Rel.Programs.Blocks.Compile Rel.Programs.Quicksort Rel.Programs.PartyCalc.Compile Rel.Programs.Chess

## Left
- Decide per G-leaf/G-keys instance: the program writes X.U where it relied on build's wrap, or (for a ⊤ the
  compiler introduces, LIFT's .top .id) change the rule. Read the first instance's plan term (probe line in s5c-2.diff).
- Then: pins from real output, delete REL_PLAN_DIFF probe (RelCompile planDiff), delete build path for
  #rel_compile closed defs; Once bodies (os, parametric defs) and text rel_program still run build's terms.
- Plan rewrites not started: comp association, expand guards, conv after plan (needs planAt keeps WF), star vs mu.
