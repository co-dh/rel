# CYL-TR handoff (WIP)

Done (0d769c0, laws green):
- `Tm.powerTm S (Sc := S)`, `Tm.powerTm_den ρ S Sc X Y`; `Tm.estConcatP_den {k os}` states the elaborated call
  `(Tm.call [k] `P none os (Tm.powerTm (var k) (id ≫ var k))).arg (est …)`. `transLax`, `estConcatP` check.
- `tmp/Probe.lean`, `Tm.probeRefl_den` deleted.

In progress:
- `fusion` failed: `R/S reads its operands whole outside a meet with a term run on demand: [[[N]]] has no universe`
  (`P` at `[[N]]`; only theorem variables have a full universe, `uniPart`). Fix tried: generic `transEstConcat(S)`
  (transLax, Fcomp, estConcatP at `α`), cited once in `fusion`.
- Left: stepFuse, cylLaws, tests (pins: est tests `{(a,1 5)}`, cost `6`).
