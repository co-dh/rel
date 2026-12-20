# MONOSTACK4 handoff (checkpoint)
Done: MonoStack defs cand/firstIn/nextIn/recs (+ #guard_msgs); Prog.lamFlatEntire (+ import LamTotal);
calc shape verified in beam (link; lamEps (lamFlatEntire rfl); foldREntire (A := I) (Λ ⊥) (Λ ...) (lamLongEntire _)
(lamLongEntire _) with rel_step [recs]; pairOutr; foldRId (A := I); foldrFusion (stackNil R) (stackCons hA hH); rel_step [nxt] rfl).
Left: NextGreater residue (cand_iff, cand_cons, firstIn_iff, nextIn_iff, recs_mem, stackNil, stackCons, nextInLink),
then nxtSpec calc, delete stackNext/stackFold/stackTotal, gates.
Errors: local notation with ⟨π₁, …⟩ needs quotPrecheck off; cand_iff simp made no progress.
