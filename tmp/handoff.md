# BAG-1 handoff
Done (commit wip, amend later): Obj.bag in Run/Core + every Run arm, Lang Syntax/Tm/Elab/Expand/Gen, ObjOrder key_prefix/key_inj (listKey_* generalised to member hypotheses), RepCanon arms.
Decision: ValsB.cols (Run/Canon.lean) refuses bag with an error: any-order storage makes equal bags give different order codes, so codes_of_row/lt_of_codes would be false. Follow-up: a per-cell sort kernel before asc/distinct/group on bag.
Left: RepCols :1375 :1678 :1783 (concat arms), RepPack, RepStruct, RepOrder, RepCast, RepWF, Lang/TableIO, GenKBits, GenSoundTest, Hom; Expand showEl prints ? for bag. Then BAG-2..5, pilot 10.8.
Build: bldM over Rep*/Lang modules, log /data/tmp/job/bag1.log.
