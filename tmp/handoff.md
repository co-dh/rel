# run-plan handoff
Done: switch `rel_compile.plan` (RelCompile.lean, default false); reify now runs inside Embed.define's `run` hook
(reifyAll, objects from the read), planRun (ported from d22d595, with Read's srcs and closeRes) when the option is on.
Measuring N: full importer build with REL_DEN_GAPS=/data/tmp/run-plan/v0 (rows `run build|plan`).
Left: commit "run-plan: switch (build modules N)", then switch modules smallest first (set_option rel_compile.plan true).
Anchors: Rel/Lang/RelCompile.lean reifyAll/planRun/compile; Rel/Run/Lang/Embed.lean define (run param);
Rel/Run/Lang/Expand.lean Read (10th part srcs).
