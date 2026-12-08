# CALC-PREM handoff (call 40)

Done:
- Core lemmas `Tm.setLamTotalComp_den`, `Tm.setLamMemDom_den` compile (scratch module Rel/Lang/TestCalcPrem.lean).
- Repro: `lamCompDomT(∋, ∋)` in a parameterless theorem builds its args as list `Tm.mem` (citationArgs restores the
  step-type fill because the step's object is open), so the premise is list `dom(Λ(∋))`; no row states it.
- Premise lookup today: `siblings ++ prelude` (Embed.lean certify/define ~1260, 1364): prelude filtered by the name
  `home == Rel.Programs.prelude`; rows of other homes are not in scope.

Left:
1. Lookup over rows of every program in `homes` (define, Embed.lean ~1360), not by the prelude's name.
2. Citation args: an object variable not bound in the theorem (parser `objectHead`, Parse.lean ~202; `S.ovars`) to be
   a citation-local open object (mvar), so `lamCompDom(∋(P(P(X))), ∋(P(X)))` states set ∋.
3. Prelude rows lamCompDom/lamMemDom, CylinderList unionTotal calc, step 3 sweep, timings.
