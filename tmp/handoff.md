# CALC-LEAN L2b handoff (agent-a0176c5693c080cfb)

## Done
- `mapDen` abbrev -> def (Den.lean:549), `listRelator` @[reducible] (Relator.lean:71); PartyCost 611/615 use the now-firing
  `mapDen_corefl` simp step. `lake build Rel` rc=0. L3 copy (P2.lean): link, linkPre, N_den close by `simp only`.
- Scratch: /data/tmp/CALC-LEAN/L2b/{run.sh,P0..P4.lean}; `sh run.sh <name>` elaborates against this worktree.
- P1/P4: hypothesis-form law `{r : Prim} (hr : r.sym = "cat") (hs : r.sig = …)` fires under simp on literal
  `Prim.mk "cat" …` rows; `Obj.inst.eq_3/eq_4` push `Obj.inst` through prod/arr. On `rowOf "cat"`: `rw`/`exact` with
  `:= by rfl` autoParams work, `simp` does not (discharger cannot prove `(rowOf "cat").sym = "cat"`).
- P3: `mapDen T = List.Forall₂ T` (and `mapDen_eq_listRelator`) never fires under `simp`, even at generic A B; `rw`
  works. `mapDen` is an `abbrev` (Den.lean:549), so the simp key is its unfolded `foldrDen …` body; listRelator's
  RHS also is not type-correct at implicit transparency.

## Left
- Fix the mapDen step for simp (candidate: `mapDen` abbrev -> def, count users first).
- Every-object prim laws (hypothesis form), generic helper lemma, rowOf decision, obligation table over `rowDens`.
- Goal test on movesPreC in /data/tmp/CALC-LEAN/L2b/P2.lean (copy of L3).

## Anchors
- Prim.den Den.lean:969-974; rowDens Den.lean:905-966; mapDen Den.lean:547-551; listRelator Laws/Relator.lean:68-98.
