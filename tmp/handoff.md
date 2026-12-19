# IMPORT-MIN handoff
Done: gates/ToModule.lean --min-imports <db> <gaps> <files> and --cone <files>; gates/import-gap.txt; 260 Rel/Bench headers rewritten.
Build: all 545 modules by name, exit 0, 0 errors. Cone (sum of transitive project imports) 61075 -> 51769.
Regenerate: git checkout 324701b -- Rel Bench, then --min-imports with the gap file.
Gap classes: meta-phase uses (#eval/#guard), opened namespaces no reachable module declares, declaration names as strings
(RunOnly), implicit instance args (Run.Core), rel_program certificates (GenSound), registry side effects (Lang.Test,
AllPrograms, GenSoundTest), index module without olean (Rel.Programs.Rel.Lang.TestRelAttr).
A '*' gap pins the whole old import list of the file (sound, not minimal).
