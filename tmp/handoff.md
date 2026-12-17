# WHERE-ROW-4 handoff (WIP)
Done: merged 05e191e and 08c37dd (Distinct.lean = 08c37dd's keysArePos via colPrefixN + header note; GenSound imports both).
filterPos gains a 2^63 guard (keysArePos_pos needs n < 2^63). FilterSound: sel?_spec moved from GenSound, Prim.den_of_sym,
dom_apply, maskAnd_spec (proved); Tm.filt?_spec in progress (induction A, B, t using Tm.filt?.induct: 5 cases).
Left: filt?_spec cases, Tab.filterPos_spec, Tm.filterGen_wf / _reps (removed from GenSound; re-add proved in FilterSound),
then Part 2 b/c.
