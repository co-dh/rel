# REL-NPROD handoff

## Done
- a9fa51d: column selection runs as metadata (Tm.sel?, GenK.select, Tm.compGen); proj 8941 -> 16 ms at 1e7.
- next commit: `Tm.pi R k hA hB` (decision D, doc/rel-architecture.zh.typ:241): one node for the column `k` of the
  schema `R`; `Schema.objR` and `Schema.proj` (one projection for rows, column sets and the outl/outr chain) in
  Rel/Run/Lang/Tm.lean; `Tm.pi_den` / `Schema.proj_den` (Rel/Lang/Den.lean) prove pi equals the chain;
  `Schema.colR` emits pi (the chain construction is gone); `Tm.sel?` and `Tm.gen` run pi as `GenK.select`
  (`Schema.projVals`), soundness in GenSound (`Tm.sel?_spec` pi case via `Schema.proj_nat`).

## Left
- surface `.sym` (column by name without `col S`): not done; needs Elab to read the source object as a schema.
- gates pointfree/listban/noreduce need `make index`, which builds every library: not run in the worktree.

## Anchors
- Tm.den pi arm is the last arm so `Tm.den.eq_24/26` (PreludePositions) keep their numbers.
