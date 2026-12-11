# UNI handoff
Done: prelude 95/99 (before 91/99, probe /data/tmp/uni/p6.lean, log /data/tmp/job/uni-p6.log).
- permConv foldUP foldrUP: `Prog.uni_one` (@[rel_hom ↓ high], Rel/Lang/Hom.lean) rewrites the printed unit universe
  `uni (Gen.oneV false (USize.ofNat 1)).1` to 𝟙, the guard Tm.uni_comp_den drops from the certified side.
- lamSumProdDom: LeanOut.tobj prints a sum object as `Obj.sum A B`, not `A + B` (instance, not reducible to Obj.sum,
  so simpa's final reducible isDefEq failed).
Left (PRX's class): pComp pConv pId pEst.
