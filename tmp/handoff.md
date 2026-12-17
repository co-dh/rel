# TRUST-DISK handoff
Done: checkSyms/readSym/readOwn removed; readDict as it lies; ownMap gets a `nul` flag (Lean model ownCol + Rust own::fit)
refusing a flagged block when the column holds no null, so readArr types Arr from block headers (no nulMask scan).
OwnTest pair added. Gates axioms pointfree listban noreduce green; cargo own tests green; build.sh syms ok.
Tick out/ diff -r vs comp-gather/out-master: identical (8 queries). proj t1 hot 6-7 ms (was 15-20).
Left (owner forks): Opt.NoMin read scan, float canonical scan in readArr, readValsB cell checks + TableIO theorems,
frame/Arr.pos materialising positions.
