# MODULE-ALL handoff (worktree /home/dh/repo/rel/.claude/worktrees/module-all, branch module-all, base efebebe)

Done (commits 51ce7b9..1c1a269): gates/ToModule.lean converts files to `module` (header via parseHeader).
1c1a269's per-file --meta lists came from error text: to be replaced by a rule, not extended.

Findings of the continuation (no source edit yet):
- (c) decide +kernel: no rel definition changed (hashes of the 24 Rel constants on the path equal main's). In a
  `module` file the kernel sees core's `Array.range` (Init.Data.Array.Basic) as an axiom: its body is not exposed
  by core. Same test decides in a plain (non-module) file. Section kind is irrelevant (expose/public/private all fail).
  `import all Init.Data.Array.Basic` makes NoMinTest's first example pass (tmp/P7.lean) -- named-case fix, not used.
  Probe: tmp/P6.lean (kernel whnf walk, descends into non-value args, reports the head the kernel cannot unfold).
- Plain-set rule "files with eval commands, closed under importers" (index syntax_node + import_edge) gives 477
  modules: the whole library. Rejected. Closure of the 8 failing kernel tests under importers = those 8 + BitRowsTest.
- Hom: `@[scoped term_elab diff] def elabDiff` needs `meta`; Lean's check is ensureAttrDeclIsMeta
  (Lean/Attributes.lean:158), called by every KeyedDeclsAttribute (term_elab, command_elab, macro, tactic, delab, ...)
  plus simproc, cpass, linters, code actions, rpc, frameproc. Keyed ones: impl.ref has type KeyedDeclsAttribute _.
- lean --run must go under cap (hook): CAP_MEM_MB=20000 cap env LEAN_PATH=... lean --run ... > log 2>&1.
- beam CLI: sh /data/tmp/beam/beam1.sh <root> <cmds-file>; no +all-diagnostics (capacity exhausted), use logError.
Left: plain-set rule for (c) decided from the environment; meta rule for (a)/(b) from syntax; Hom meta rule;
FoldUP listSnoc/listCons expose cause; regenerate from efebebe; builds; the two Built-count measurements.
