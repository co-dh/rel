# TAKE-SHORT-2 handoff (call 40)

Done:
- Merged master (8adaf80, then 6d33680) into 8fee15f: commits d0c64b4 + merge on top.
  Lean.lean ours (split/rsplit G), TestFrameTyped theirs, PreludeRTake + TestFrameUnbounded removed,
  Test/TakeDrop.lean rewritten (rel_module, G expectations), Test/Lists.lean dm/da* on rdrop/drop {((),1)}.

Left:
- Build changed modules (job ts2-b1), fix #guard_msgs from build output.
- O(1) run row for split/rsplit (Tab op from existing kernels modelled on Tab.uncons/unsnoc/atIx), soundness
  (wf/den/rowOK/kernRows), theorem tying row to split/rsplit; n must reach the row as a relation parameter (rel_fuse arity).
- Micro bench take5/drop5 per sym in Bench/Tick.lean (before/after), gates, syms, tick out/ diff.

Anchors: Rel/Run/List.lean Tab.uncons/unsnoc; Rel/Run/Power.lean Tab.atIx; Rel/RepWF.lean atIx_wf; Rel/RepTabDiv.lean atRow_den;
Rel/Run/Lang/GenK.lean kernRows ~446; Rel/Lang/GenSound.lean rowOK_at ~819.
