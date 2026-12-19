# MODULE-ALL handoff

## Done (gates/ToModule.lean)
- `--plan <files> -- <evaluating modules>`: plain = evaluators no imported non-evaluator needs, plus roots importing a
  plain file; every other plain file becomes a module with each line number kept (`module`/`public`/section on the
  import lines, so `#guard_msgs` texts quoting a line stay identical).
- Keyed-attribute declarations (`term_elab`, `command_elab`, ...) get `meta` (addMetaKw, through `in`/`mutual`).
- Already-module files imported by converted files get `@[expose]` on their `public section`.
- `--meta-closure <file>` after its imports are built: elaborates with `compiler.relaxedMetaCheck`, closes `meta` both
  ways over the definitions, maps internal/hygienic names to their owner, adds `public meta import` for imported refs.

## Reproduce
git checkout efebebe -- Rel Bench test; lean --run gates/ToModule.lean --plan @/data/tmp/mx/plan-files.txt -- @/data/tmp/mx/plan-evals.txt;
then build the module list and run --meta-closure on each module lake marks failed, until none changes
(Export, RelAttr, LitDen, RelCompile).

## Left (2 modules red)
- Rel.Programs.Prelude.Lean.Compile: #rel_compile prints nothing. RelAttr.declsIn skips every declaration with no
  range (`let some dr ← findDeclarationRanges? c | continue`), and in the module system declRangeExt exports no
  ranges to importers (DeclarationRange.lean: exported := #[]). Fix declsIn: an imported module's order from
  moduleData.constNames, not ranges. Its 75 importers were not built.
- Rel.Lang.TestRelAttr (7) sEqDen: `@[rel den]` sees a non-thmInfo for a theorem in a module; findAsync? kind also
  failed. Not re-pinned.

## Measurements (Built Rel lines, module list build)
- Allegory corefl_le_comp_self proof edit: 13 (Allegory + 12 plain files).
- Prog linBodyMono proof edit: 6 (Prog + 5 plain files). An instance-field proof (line 952): 81, exposed body.
