# TAKE-SHORT handoff
Done: Source.lean rows sized/split/rsplit/take/drop/rtake/rdrop (user's final spec, `C` named `sized`: the .rel parser reads C as an object);
Lean.lean twins replace the Haskell take/drop and nat rdrop/rtake; PreludeRTake.lean deleted.
Left: regenerate SourceLean (REL_CALC_EMIT), callers of take(-1)/drop(-1) -> last/rdrop(1) (ListFix up/down/splitOn,
Frame lastOrNothing/describe, FrameJoin aj, Test/TakeDrop), PreludeTakeDrop + cutLit users (Cylinder, ListFix laws,
SortConcrete, Edit, PreludeMerge, PreludeThinL), span row (Tab cut) for split/rsplit.
Logs: /data/tmp/job/ts-*.log
