# MODULE-ALL handoff (worktree /home/dh/repo/rel/.claude/worktrees/module-all, branch module-all, base efebebe)
Done: gates/ToModule.lean (modes: files -> module; --meta f M...; --meta-all f; --imports files); conversion of all 340 files
(commit 50f0d94); meta-import fixes for 17 test files; FoldUP listSnoc/listCons @[expose]; Diag/Export, Lang/RelAttr -> public meta section.
Left: (1) 'decide +kernel' in tests fails inside a *public* section (works private): leaf test modules (nobody imports them)
should drop the '@[expose] public section' line; ScatterTest is imported by BitRowsTest so needs splitting.
(2) rebuild by module name (hook refuses 'lake build RelRun Rel'; classifier denied it too) -- the full build was not possible
from this agent; named modules only. (3) Laws/Map + AopA9_2_Edit type mismatches were due to listSnoc/listCons not exposed (fixed, unbuilt).
(4) measurement of Allegory / Laws.Prog proof edits not done.
Errors seen: 'Invalid meta definition ... consider adding public meta import M' (apply with --meta); 'definition not exposed'.
