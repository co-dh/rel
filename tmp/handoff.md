# MODULE-ALL handoff (part 4, done)

## Done
- Merged master bbc945b (AllPrograms: master's text, then converted).
- gates/ToModule.lean: --plan converts every file (the syntax plain rule is gone); --plain <file> -- <files> decides a
  failing module by the elaborator: plain iff its plain form elaborates in-process with Lake's setup.json (dynlibs,
  plugins, options); then it and its importer closure are unconverted (header only), each printed with its reason.
- Plain (9): Rel.Kernel.{NoMin,Seen,Join1,Coc,Scatter,Gather,Scan,Asc}Test: decide +kernel "failed to reduce";
  Rel.Kernel.BitRowsTest: imports Rel.Kernel.ScatterTest. No --meta-closure pass was needed.
- Expand.addConst exports its constant with its value (TestCompile reads n.shares across modules).
- 545 modules green; test/AllCovered passes. Bench: all 14 were plain under the old rule (evaluators); now modules.
- Measurements: Allegory edit rebuilds Rel.Core.Allegory only; Prog edit rebuilds Rel.Lang.Laws.Prog only.

## Left
- TestCompile (lake build TestCompile): only red on its time gate, Rel.Programs.OddEvenJump.prog 1105/1144 ms > 1000;
  no master build of TestCompile to compare.
- test/DiagCylLaws fails in master too (Rel.Programs.cylinder unknown).
