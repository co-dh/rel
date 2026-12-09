# L3p handoff (call 40)

Done
- Probes in /data/tmp/CALC-LEAN/L3p (Probe.lean, T0, T1, T2; run.sh <name> builds one file).
- T0: `simp only [Tm.den, Tm.argDen, Val.args, Prim.den_mapRow, Relation.eq_comp, mapDen_eq_listRelator]` leaves only
  `Prim.den` on literal rows (union: elems/unelems; est: est with dom arg; elems). Constructors (fold, lam, mu, nu, call)
  already go to `foldDen`/`lamDen`/`Core.Rel.mu` by `Tm.den`'s own clauses: no law needed.
- moves/trans are inlined in theorem statements; test them on `cylinderList.moves.body` etc. (Tm at placeholder objects).

Left
- General row fix: rewrite `Prim.den <literal> A B ss` to its `rowDens` entry (one source for every row), proving
  `find?` by rfl and `Prim.objs … = some σ` by simp [Prim.objs, OExp.unify, List.lookup, Option.orElse, …].
- T.lean with the 8 tests, build the new Rel/Lang module, report.

Anchors
- Prim.den Den.lean:969, rowDens Den.lean ~898-965, Sem.one Den.lean:669, Prim.objs Rel/Run/Lang/Tm.lean:174.
