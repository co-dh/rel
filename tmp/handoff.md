# CALC-FIRST round 3 handoff

Done (unbuilt WIP commit): calc conversions in A4_6 (lamAbsorption, existsImageEqLamBigUnion), A7_3_Party
(partyAbsorb), A7_7_MSS (mssStepPlus), Mss (toShapeSafe row deleted, linear cites toShape), Prefix (prefixRow row
deleted, prefixFold unfolds `≜ prefix`), A7_7_Filter (filterAlg), A7_7_TakeWhile (takewhileAlg), A6_2 (relCataLeComp,
compLeRelCata), A4_2 (simpleOfCompId), A5_6 (prodNiUnionSlide, lamProdNiProj), A5_2 (prodMapOutlLe/OutrLe).
Left: build each (`lake build Rel.Programs.<m>`; single-file lean fails: no native kernels), revert failures into
/data/tmp/CALC-FIRST/audit2.md D section, delete `_den` lemmas with no user (movesLax_den stays: attic/Cylinder.lean:87).
Errors: lean stderr lands in /data/tmp/job/<CAP_JOB>.log.
