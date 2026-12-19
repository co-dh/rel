# MODULE-ALL handoff (part 3, done)

## Done
- RelAttr.declsIn: an imported module's order from `declOrderExt` (exported (name, written) list: declarations with a
  range in source order, then generated ones); a name with no record is an error naming it.
- Theorem tests read `wasOriginallyTheorem` (a module exports a theorem as an axiom): RelAttr, RelCompile
  (decl, convs, leafLaws), Embed fold. TestRelAttr (7) gives the old message.
- Embed.addCut marks the `Program`/`Decl` constants `meta`: later commands evaluate them (`programOf`).
- All 545 Rel/Bench modules build green (list /data/tmp/mx/mods.txt minus test.*).

## Measurements (Built Rel/Bench lines)
- Allegory corefl_le_comp_self le_rfl -> (le_refl C): 35 (22 Rel + 13 Bench).
- Prog linBodyMono le_rfl -> (le_refl S): 28 (16 Rel + 12 Bench).

## Not built
- test/AllCovered fails here and at efebebe alike (the 6 `*.Compile` modules are missing from AllPrograms); master
  bbc945b adds those imports, and a module AllPrograms cannot import them while they are plain: re-plan after merging.
- test/DiagCylLaws fails in master too (`Rel.Programs.cylinder` unknown).
- test/AllCovered, test/DiagCylLaws belong to no lake lib; test/TestCompile is lib RelGate (master only).
