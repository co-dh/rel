# LEAN-FLOAT-CYL handoff

Diagnosis (corrects the earlier one): the "chain ends at …" error of a truncated `fusion` is thrown by the static check
at Embed.lean:158, before `certifyCalc`; so the bisect never certified a step, and `≜ gen` is not the culprit. The
`failed to synthesize LE (Obj.inst … [.., ?m] …)` comes from `calcMatch`'s conversed reading (Embed.lean ~687,
from bb88754 CALC-FIRST alSplit): the whole-step `bySimp` misses and restores, unassigning the citation's open object
(the `𝟙` of `zipLax(est(R))`, Cylinder:139), then `mkAppM LE.le` on `L°` whose type still holds `?m` throws.
Reproduced in /data/tmp/lfloat/LeObj.lean (mkAppM LE.le on that exact type throws).

Fix (committed): the conversed relation's type is unified with the step's relation type first, as `bySimp` does for the
direct reading; restore on miss.

Left: build Cylinder, CylinderList, ListFix; time `fusion`; build tests WalkTest/DiagBranch/DiagCylLaws and RelRun Rel.
