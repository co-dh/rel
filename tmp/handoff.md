# CYL-TR handoff (WIP)

Done: Rel/Programs/Cylinder.lean — new `trans` (`⟨𝟙, head positions(𝟙)⟩cp F(Λ(flat(∋ ix))) where ix ≜ cat° ⟨π₁ length,
π₂ at(0)⟩`), `P(S) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°`, `transLax` restated with `F(P(S))`, new law `estConcatP`, fusion calc
step through `F(P(est(R)))`, trans tests re-pinned (sorted entries).

Left: Rel/Lang/Laws/Cylinder.lean — `Tm.transCall` / `Tm.transLax_den` for the new term (the old fold-based ones
are stale), `Tm.estConcatP_den`; build `Rel.Lang.Laws.Cylinder Rel.Programs.Cylinder`.
