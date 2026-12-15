# SET-FINSET-3 handoff

## Done (Part 1, committed)
- ValsB.WFOn bag arm: each owned cell's keys non-decreasing (RepCanon); Pack/Table checks: bag = non-strict asc.
- Tab.memAt (Run/Div): members paired with their offsets; `mem` = canon of memAt without the offset.
- Tab.bagify (Run/Power) = lamOf X (canon (memAt X)), offset dropped: sorts like setify, keeps equal members.
- Proofs: memAt_holds, memAt_wf, mem_holds, memAt_perm, bagify_parts, bagify_holds (RepTabDiv), bagify_wf (RepWF).
  sliceRows_map moved RepAlpha -> RepPack beside sliceRows_getElem?.
- Green: Rel.RepWF Rel.Lang.GenSound Rel.RepChecks.TabDiv Rel.RepWFOps Rel.Lang.GenKSpec Rel.Run.Lang.TmGen
  Rel.Lang.TableIO Rel.RepCast Rel.RepSums Rel.RepStruct.

## Left
- Part 2: ValsB.cols bag arm = arr arm; bag arms of cols_wf (RepCanon ~940), row_of_codes (~1490),
  codes_of_unowned (~1705), codes_of_row (~1870), lt_of_codes (RepOrder ~332); Obj.key_bag lemma.
- Part 3: #guard bag column through asc/distinct/group.
- make noreduce listban pointfree axioms; lessons file.

## Anchors
- build: CAP_JOB=set-finset-3 CAP_MEM_MB=20000 cap lake build <mods>; log /data/tmp/job/set-finset-3.log
