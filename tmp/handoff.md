# REL-NPROD handoff (call 40)

Done (uncommitted -> WIP commit):
- Rel/Run/Lang/TmGen.lean: Tm.sel? (id/outl/outr/comp/pair as a map on Vals columns), GenK.select (lift1, metadata only),
  Tm.compGen (R ≫ S: S or its head a selection -> select, else GenK.comp); Tm.gen comp case calls Tm.compGen.
- Rel/Lang/GenSound.lean: Tm.sel?_spec, GenK.select_wf, GenK.select_sound (checked in /data/tmp/rel-nprod/s.lean);
  gen_wf/gen_sound comp cases edited for the old inline match -> must be redone over Tm.compGen
  (write Tm.compGen_wf / Tm.compGen_sound lemmas, hc with GenHyp for the peeled T: hl.2.2).

Left: compGen lemmas + gen_wf/gen_sound comp cases; build GenSound, Bench.Tick; bench; pi(k) constructor
(Tm.pi, den, bridge theorem, col? emitting pi); .sym syntax.

Errors seen: Tm.sel? with index patterns (.prod _ _) made equation lemmas whnf-timeout -> use plain patterns.
Inline nested match in Tm.gen broke simp [Tm.gen] equations -> moved to Tm.compGen.
