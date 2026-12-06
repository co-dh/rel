M2 handoff
Done: 6 zero-use rows removed (commit d0eb6a2).
lean-refactor collapse is unusable here: its whole-repo verify build fails (Rel.Core.Fix/Div/RelRun:shared out of date) and it stops at every file with ambiguous spelling. Doing rows by sed + own build.
WIP: Den.lean Core.Rel.le_refl -> _root_.le_refl; Embed.lean mkAppM name -> le_refl.
Left: le_refl removal (sites Relator:121, EmbedTest:289, Along:109, Core/Rel:116), then comp_assoc,id_comp,comp_id,recip_comp,recip_recip,le_antisymm,le_trans,inter_le_left/right,le_inter,zero_le. Site list /data/tmp/job/m2-sites.txt
