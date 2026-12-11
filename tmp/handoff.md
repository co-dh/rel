# GENE handoff
Done (uncommitted build): Rel/Run/Lang/Embed.lean LeanOut: call closure returns (printed name, constant); Tm.call arm reorders args by new denKs (c.den rhs rho-order). Fixes Frame nulls->filterBy arg order (FrameLean line 132). NOT yet built: .lake seed pending (seedwait-aa2cf01634ca3b1f5 behind main-index3).
Left: build Rel.Run.Lang.Embed; make gen-lean GEN_PROGS=Rel.Programs.Frame; Chess blowup (nullary/specialised callees inlined, lines up to 1.1MB, heartbeat timeouts 173..218); A8_4 <R,pi2> >> pi1 law in rel_hom.
Errors: idx-sql needs --db /home/dh/repo/rel/.lake/build/refactor-index.duckdb.
