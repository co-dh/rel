# TAKE-SHORT-3 handoff (done)

- Base e3dc4c2; merge master 63aab6c (7e3ece2, SourceLean by make gen-lean).
- FrameCalc: `rows U w x` turns a prelude list word on x's positions back into a frame (length/first of the kept
  run, dense positions); Take/Drop/RTake/RDrop = rows U (take|drop|rtake|rdrop n). No truncation: n > count or n < 0
  gives no frame (owner M).
- Tests moved: TestFramePos tm3/tm10/dm3/dm10 to RTake/RDrop; tm10 = no frame; Bench.FrameBench a3 (topK 10 of 3) = no
  frame; Bench/Chess guard back to `whnf`.
- Green: importer build ts3-b5, make axioms pointfree listban noreduce (ts3-gates2), crate/build.sh syms, tick out/
  diff -r vs master (8 queries at 1e3, empty).
- take5 1e7 1T hot: 977/1104/1130 ms; rtake5 885/826/779 ms (prelude take, not FrameCalc; unchanged by this item).
- Out of scope: Rel/Programs/Frame.lean's rel_program Take/Drop still truncate.
