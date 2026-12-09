# Plan

Open work only; a done item is deleted here and recorded by its commit. Replaces `items.json` (whose history is in git
up to the commit that removed it).

## CALC-LEAN — rel_program proofs are Lean calc

Design: `doc/calc-lean.zh.typ`. Measured basis: `/data/tmp/CALC-LEAN/results.md` §11, §12; `L3.lean` (movesPreC as a
Lean calc over `Core.Rel`, linked to the program's theorem). Every step goes to opus.

1. `≫` in `Rel.Core` as notation for Mathlib `∘r`; primitive laws (`L.den`, …) restated so they hold at every object,
   including `Obj.inst σ …`, so `simp` fires on the rows a program's theorem holds.
2. The generator emits, per definition `d`, `d.rel` (a `Core.Rel` def) and `d.den : ⟦d⟧ρ = d.rel …`, proved by
   `simp only` over the primitive laws and the earlier `den`s (decision F).
3. CylinderList's 41 theorems rewritten as Lean calc with the five step forms (law, `by rw`, `by grw`, `by unfold`);
   no tactic appended after `rw`/`grw` (decision B). Re-measure the 8 steps that failed on the `⟦−⟧ρ` route and the
   old matcher gaps: DUPVAR (a law with a repeated variable), SUFFIX (a row under a trailing suffix), EQLE (an `=`
   premise giving a `⊑` premise), the `pMap` premise. Then the other programs, including the ~21 steps whose `by`
   holds an arbitrary tactic (`A6_7`, `A6_3`, `A7_7_TakeWhile`, …): rewritten to the step forms, or the hand part
   lifted into a Lean theorem that is cited.
4. `by` in a rel_program accepts only `rw`/`grw`/`unfold`/`intro`.
5. Delete the matcher in `Rel/Run/Lang/Embed.lean` (`calcMatch`, `lawInContext`, `unifyConv`, `dropCasts`,
   `siblingValuation` and helpers) and CylinderList's wrapper theorems (`upN`, `downN`, `idN`, `upDom`, `downDom`,
   `upIdDom`, `nonEmptyComp`): a one-step calc citing a row that states the same fact elsewhere is not a calc.

## 9.9 — companion derivations as rel_program calc

Rewrite the Lean derivations of freyd's companion as Rel calc, checked by rel. Both versions stay; freyd's
`AOP/A*.lean` proofs are not touched; no diagram exporter for now (owner D, 2026-11-26).
- Done: A6_7 star rows, takewhileMono, divSelfCompSelf, S2_10 domCompLe (a232e40); movesTotal (9.9b), setifyLax
  (9.9c, 8384488); lamLax, pEst prelude rows (9.9f partial, b45bf46).
- Left, waiting on CALC-LEAN: A6_3 hyloLeOfPrefixed/hyloFixed; CylinderList unionTotal, cpTotal, upDom/downDom;
  alpha713 (9.9e, book 7.13); collectEst; transLax (9.9g, waits on TRANS-SEED). Lessons: `/data/tmp/9.9a`, `9.9d`,
  `9.9e`, `9.9f`, `9.9g` `lessons.md`.

## TRANS-SEED — trans without the nil seed

Decided Y (2026-12-08): `trans ≜ P(N(τ)) elems fold1(𝟙, zip N(cup))`, no `nil` for ∅; `transLax` restated
`P(N(S)) trans ⊑ trans N(P(S))` as a ~6-step calc; new rows `pSetify`, `setInv`, `cupLax`, three laws of
`zip N(cup)`, `tauLax`, `zipCupLax`, `joinLax`. Value changes only on sets mixing `[]` with non-empty rows. Unverified:
`P(N(τ))` runtime cost. Notes: `/data/tmp/9.9g/lessons.md`.

## GEN-RELATOR — relator laws as Relator instances

About 17 functor laws become instances of the existing `Relator` structure instead of separate proofs. Measured
2026-12-05: 0 relator instances in Lean today.

## Kernels

- ADJ-R: a sort-free pullback, only if a measurement shows its sort is slow; tied to the sorted form by a theorem.
- COMP-RANGE: blocked `≫` reads all rows in each block; read only the block's row range, and cheapen the split's sort.
- GRADE-PAR: the radix grade in `asc` is single-threaded and about three quarters of its time; parallelise or cut
  passes.

## Tools

- TOOL-COLLAPSE-MULTI: `lean-refactor collapse` takes several `(d r)` pairs and builds once, like `rename`.
- CAP-PERF-SAMPLE: `cap`'s closing perf profile fails with "failed to process sample [Bad address]".
- CCG-SEED-RACE: a worktree dispatched while main builds fails to copy `.lake`.
- CCG-SANDBOX-STUBS: empty sandbox stub files get committed by an agent's `git add -A`.
- CCG-BRIEF-PRIVATE: `brief` accepts only `_private.…` names, not a private declaration's source name.
- CCG-GIT-MASK: the sandbox leaves a 0-byte read-only `.git/config.lock`; cc-guard's mask sweep must cover `.git`.
- CCG-TEST-HERMETIC: guard-test results depend on `/tmp/.git`.
- CCG-SEED-BOUND: the seed wait is bounded below the hook timeout and denies on expiry.
- CCG-PARSE-QUOTE: `<name>` inside single quotes is parsed as a redirection.
