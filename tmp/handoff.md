# JOIN-RUNS handoff (call ~40)

## Done
- Merged 446884d (c9e6c63). No source edits yet.
- Baseline profile (perf, other worktree build incl. 446884d): /data/tmp/set-unsorted/join-runs/perf-join-t1-hot-r1.data,
  self table join-runs/self.txt. Clean timing not yet taken (own .lake seed still waiting on main's build).
- Join body (printed, join-runs/p2.lean): tickJoin.joined = (innerJoin call [2,3,0,1]).arg(pi sym Tick).arg(pi sym Ref)
  .arg(var 0).arg(var 1) ≫ ⟨π₁ π price, π₂ π sector⟩. innerJoin body = asc(ran(⟨𝟙, (v0 v2)(v1 v3)°⟩)) ≫ ⟨π₁ v0, π₂ v1⟩.

## Current path (kernel calls, perf children share of ~41 s perf-inflated run; ~5.4 s clean)
| step                                   | share | minimum                    |
|----------------------------------------|-------|----------------------------|
| comp(x,a): Tab.ran of 1e7 tick tuples  | 23%   | none (x a is a column map) |
| idU / select / kjoin1 on tuple cols    | 28%   | 468 lookups                |
| pair/bound/cut + ran nubs              | 27%   | none                       |
| asc (kasc) of 1e7 pairs                | 26%   | none (keys = positions)    |
| ⟨π₁ x, π₂ y⟩: two 2e7 compGroups       | 13%   | gather sector by hit       |
Minimum: x.a and y.b are row maps; y keys distinct -> scatter j+1 into a 4845-slot index, gather per tick row (or per
run: kseen 468 firsts + broadcast); output ⟨price (referenced), sector gathered⟩ at keys = positions.

## Left
- Tm.gen .arg call-site hook Tm.joinGen (template: Tm.filterGen in e41019b, file join-runs/FilterSound.ref.lean),
  Tab-level fast join, Tm.JoinBody matcher, proofs _wf/_reps, build, diff, time, gates.
