# TAKE-SHORT-3 handoff (call 40)
Done: master 63aab6c merged (7e3ece2, SourceLean via make gen-lean, ListFixLean/PartyLean kept).
WIP: FrameCalc Take/Drop/RTake/RDrop = rows U (take|drop|rtake|rdrop n) x, rows = dom x; asc U (positions in summarize w x via ∋); x.
  Row.«at» with a variable index is not readable by #rel_compile (it reads Row.at as the word at(i)), hence asc.
  TestFramePos: tm3/dm3 -> RTake/RDrop 3, tm10 -> RTake 10 = [] (was all 8 rows), dm10 RDrop 10 = [] (unchanged).
Left: build FrameCalc + importers (job ts3-b*), fix #guards/doc comment lists, gates, syms, tick out/ diff, time take5.
Scope note: Rel/Programs/Frame.lean (rel_program frame) Take/Drop still truncate; not touched (brief names FrameCalc).
