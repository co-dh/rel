# L3 handoff (checkpoint at call 40)

## Done (uncommitted build, untested)
- `Rel/Run/Lang/DenAttr.lean`: `register_simp_attr rel_den`; imported by `Rel/Lang/Den.lean`.
- `@[rel_den]` on `Prim.den_mapRow` (PreludeRows) and `mapDen_eq_listRelator` (Laws/Relator).
- `Embed.denSimp`: discharger factored out as `denSimp.denDischarge` (reusable by the generator).

## Left
- Embed.lean: import `Rel.Run.Lang.DenAttr` (meta); write `genRel` after `liftTermElabM (Expand.emit n r)` in
  `define` (~line 1393): per Once (`r.2.2.2.2.2.1`) and closed def (`r.1`): render `(Expand.tmE #[] t).run' {}`,
  abstract placeholder atoms `Expand.oE (.atom ph_i)` to Obj fvars, simp `Tm.den ρ t` with `denRules` + rel_den,
  abstract `ρ k A B` to params; closed iff no ρ and no Den-module constant left; emit `d.rel`, `d.den` (rel_den),
  `d_mono` via gcongr, relator-map abbrev + `_comp`/`_id`; record unclosed.
- Build `CAP_JOB=L3 cap lake build RelRun Rel`; table for CylinderList, counts, timing.

## Anchors
- `Tm.den : Val → {A B : Obj} → Tm A B → Rel` (Den.lean:983), applied as `mkAppN (mkConst Tm.den) #[ρ, a, b, t]`.
- `termAt` Embed.lean:382, `denRules` 433, `DenMemo.new` 567, `denSimp` 581, `define` 1367.
- Probe: /data/tmp/CALC-LEAN/L3gen/Probe.lean.
