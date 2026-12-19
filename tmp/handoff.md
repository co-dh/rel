# IDX-GAPS handoff (checkpoint)
Done:
- lean-refactor ff54e3d (in /data/tmp/lr-master, installed): src_ref gets every constant of terms no kept decl holds
  (instantiated with final mctx: instances in #guard/#eval/example); open_ns.opened column (schema 17); module_need
  view adds use_site as kind 'site'. Fixture scripts/test-elabuses.sh passes; open-qualify, rename-rows, index-stale,
  rename-selfns pass.
- rel gates/ToModule.lean: --min-imports reads module_need (JSON), open groups need one home (smallest closure among
  the old closure), meta-phase reachability of needed modules kept.
- Baseline build of all 547 modules at b666ea3: /data/tmp/job/idxgaps-base.log, warnings /data/tmp/idxgaps/warn-base.txt;
  baseline cone 52099 (/data/tmp/idxgaps/cone0.log).
Left: reindex (running, /data/tmp/idxgaps/index1.log), drop gap lines, run --min-imports @/data/tmp/idxgaps/files.txt,
  build all modules by name, compare #rel_compile warnings, cone after, iterate on failures.
