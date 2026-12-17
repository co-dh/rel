# TAKE5-GROUP handoff

## Done
- Row `groups(c) : N -> C x [N]` (q's `group c`), den `byDen T Eq`; `Tab.groups` (runs: cells over `Arr.pos`),
  `groups_holds`, rowOK_groups; aggregateCol = `groups(c) <pi1, pi2 f>`.
- take5 690 -> 245 ms, rtake5 690 -> 246 ms (1e7, 1 thread, hot, vs master 359af25); 8 other queries equal; out/ diff
  empty; gates axioms pointfree listban noreduce and crate syms exit 0.

## Left
- take(5) on the cells still concatenates every cell (catCells, 1e7 positions) before join1/seen: the take on a
  pos-cell column as a metadata op (hi := min(lo + n, hi)) is the next step to the ~2 ms floor.
