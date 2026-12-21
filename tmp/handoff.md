# RELC-SCOPE handoff

Done (owner chose G, 2026-12-20):
- #rel_compile compiles only what no earlier command of the module compiled (`compiledExt`); earlier programs are
  opened as imported ones (`Expand.read`: same-module homes keep their own number aliases).
- Resolver: an earlier program's name that Lean resolves from the current scope to another declaration is hidden from its
  `open`; a base object two opened programs declare is declared again by the program (`bases`).
- TestRelCompile.Opened declares its own Num, U, x; pins updated (`leq TestRelCompile.U`).
- doc/rel-lean-subset.zh.typ step 2 and the run-path bullet state the new scope; PDF rebuilt.
- All 132 `#rel_compile` modules green: /data/tmp/relc-scope/full2.log. TestFrameCols messages equal before.log.

Left: nothing.
