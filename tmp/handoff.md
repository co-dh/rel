# MODULE-ALL handoff (part 4, in progress)

## Done
- Merged master bbc945b (AllPrograms: master's text, then converted).
- gates/ToModule.lean: --plan converts every file (no syntax plain rule); --plain <file> -- <files> decides a failing
  module by the elaborator: plain iff its plain form elaborates (in-process, with Lake's setup.json dynlibs/plugins/options),
  then unconverts it and its importer closure, printing each with the module form's first error.
- Plain now (9): Rel.Kernel.{NoMin,Seen,Join1,Coc,Scatter,Gather,Scan,Asc}Test: decide +kernel "failed to reduce";
  Rel.Kernel.BitRowsTest: imports Rel.Kernel.ScatterTest.
- All 545 modules green (mx-b2); test/AllCovered passes (lake env lean).

## Left
- test/TestCompile: "no definition Rel.Prelude.prelude.shares" (lake env lean with --load-dynlib relk, RelKernel):
  a #rel_compile-generated def in a module importer; find where .shares is added.
- Bench: why 12-13 Bench modules rebuilt per proof edit (were plain; now converted) — re-measure.
- Measurements: Allegory corefl_le_comp_self le_rfl->(le_refl C); Prog linBodyMono le_rfl->(le_refl S).
