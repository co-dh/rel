# FIXM handoff
- done: merged 5f11449 (ff); Embed: REL_LEAN_EMIT writes the module only (no emitPatches), a lean row absent from env throws, theorem rows cite constOf n t ++ rel; Makefile gen-lean/gen-lean-check emit per program in GEN_PROGS order (cp / cmp), then build GEN_MODS.
- left: build Rel.Run.Lang.Embed; cmp REL_CALC_EMIT vs REL_LEAN_EMIT output on A5_7; make gen-lean; commit regenerated modules; make gen-lean-check; build importers; lessons ## FIXM.
- cause: 3dd7cc2 (LTH2) based before 880df6a (STEP6), so SourceLean cites deleted prelude.X'.
