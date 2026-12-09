# Plan

Open work only; a done item is deleted here and recorded by its commit. Each piece names what it needs; a piece
whose needs are done can run beside any other such piece. Replaces `items.json` (whose history is in git
up to the commit that removed it).

## CALC-LEAN — rel_program proofs are Lean calc

Design: `doc/calc-lean.zh.typ`. Measured basis: `/data/tmp/CALC-LEAN/results.md` §11, §12; `L3.lean` (movesPreC as a
Lean calc over `Core.Rel`, linked to the program's theorem). Every piece goes to opus.

What makes the migration parallel: L4 gives EVERY program theorem its `Core.Rel` statement, whatever its proof style,
so a new-style calc can cite a theorem of a program not yet migrated, and the old matcher keeps checking the rest
until L8.

| id | piece                                                                                                                                                                                                                 | needs  |
|----|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|--------|
| L1 | `≫` in `Rel.Core`, notation for Mathlib `∘r`                                                                                                                                                                          | —      |
| L2 | primitive laws (`L.den`, …) restated at every object, `Obj.inst σ …` included, so `simp` fires                                                                                                                        | —      |
| L3 | generator emits per definition `d`: `d.rel` (a `Core.Rel` def) and `d.den : ⟦d⟧ρ = d.rel …` by `simp only` over the primitive laws and earlier `den`s (decision F)                                                    | L1, L2 |
| L4 | every program theorem `t` gets `t.core`, its `Core.Rel` statement, proved from `t` by rfl shape + `simp only [*.den]`                                                                                                 | L3     |
| L5 | a rel_program theorem body may be a Lean calc over `Core.Rel` with the five step forms (law, `by rw`, `by grw`, `by unfold`), nothing appended after `rw`/`grw` (decision B); the old form still checks               | L4     |
| L6 | pilot: CylinderList's 37 theorems as Lean calc; re-measure the 8 steps that failed on the `⟦−⟧ρ` route and the old gaps DUPVAR, SUFFIX, EQLE, `pMap` premise; write the pattern into `/data/tmp/CALC-LEAN/lessons.md` | L5     |
| L7 | delete CylinderList's wrapper theorems (`upN`, `downN`, `idN`, `upDom`, `downDom`, `upIdDom`, `nonEmptyComp`)                                                                                                         | L6     |
| M1 | migrate `Prelude/Source` (43 theorems)                                                                                                                                                                                | L6     |
| M2 | migrate `ListFix` (64)                                                                                                                                                                                                | L6     |
| M3 | migrate `Aop/A1_*`–`A5_*` (≈70)                                                                                                                                                                                       | L6     |
| M4 | migrate `Aop/A6_*`–`A9_*` (≈80; holds most of the ~21 arbitrary-tactic `by` steps: `A6_7`, `A6_3`, `A7_7_TakeWhile`)                                                                                                  | L6     |
| M5 | migrate `Aop/S2_*` (34)                                                                                                                                                                                               | L6     |
| M6 | migrate the rest: `Mss`, `Cylinder`, `AnyPull`, `AllBy`, `Party`, `Prefix`, … (≈50)                                                                                                                                   | L6     |
| L8 | delete the matcher in `Rel/Run/Lang/Embed.lean` (`calcMatch`, `lawInContext`, `unifyConv`, `dropCasts`, `siblingValuation`, helpers) and the old proof form                                                           | M1–M6  |
| L9 | `by` in a rel_program accepts only `rw`/`grw`/`unfold`/`intro`                                                                                                                                                        | M1–M6  |

An arbitrary-tactic `by` step in M1–M6 becomes the step forms, or its hand part is lifted into a cited Lean theorem.

```
L1 ─┐
    ├─ L3 ─ L4 ─ L5 ─ L6 ─┬─ L7
L2 ─┘                     ├─ M1 ┐
                          ├─ M2 │
                          ├─ M3 ├─ L8
                          ├─ M4 ├─ L9
                          ├─ M5 │
                          └─ M6 ┘
```

## 9.9 — companion derivations as rel_program calc

Rewrite the Lean derivations of freyd's companion as Rel calc, checked by rel. Both versions stay; freyd's
`AOP/A*.lean` proofs are not touched; no diagram exporter for now (owner D, 2026-11-26).
- Done: A6_7 star rows, takewhileMono, divSelfCompSelf, S2_10 domCompLe (a232e40); movesTotal (9.9b), setifyLax
  (9.9c, 8384488); lamLax, pEst prelude rows (9.9f partial, b45bf46).
- Left: A6_3 hyloLeOfPrefixed/hyloFixed (needs M4); CylinderList unionTotal, cpTotal, upDom/downDom;
  alpha713 (9.9e, book 7.13), collectEst (need L6); transLax (9.9g, needs T2). Lessons: `/data/tmp/9.9a`, `9.9d`,
  `9.9e`, `9.9f`, `9.9g` `lessons.md`.

## TRANS-SEED — trans without the nil seed

Decided Y (2026-12-08): `trans ≜ P(N(τ)) elems fold1(𝟙, zip N(cup))`, no `nil` for ∅; `transLax` restated
`P(N(S)) trans ⊑ trans N(P(S))` as a ~6-step calc; new rows `pSetify`, `setInv`, `cupLax`, three laws of
`zip N(cup)`, `tauLax`, `zipCupLax`, `joinLax`. Value changes only on sets mixing `[]` with non-empty rows. Unverified:
`P(N(τ))` runtime cost. Notes: `/data/tmp/9.9g/lessons.md`.
- T1: the new `trans` definition and its `#guard`s, value checked on the CylinderList tests (needs —).
- T2: the rows and the `transLax` calc (needs T1, L6).

## GEN-RELATOR — relator laws as Relator instances

About 17 functor laws become instances of the existing `Relator` structure instead of separate proofs. Measured
2026-12-05: 0 relator instances in Lean today. Needs L2 (both restate the primitive laws).

## Kernels

- ADJ-R: a sort-free pullback, only if a measurement shows its sort is slow; tied to the sorted form by a theorem.
- COMP-RANGE: blocked `≫` reads all rows in each block; read only the block's row range, and cheapen the split's sort.
- GRADE-PAR: the radix grade in `asc` is single-threaded and about three quarters of its time; parallelise or cut
  passes.

## Tools — on hold (owner 2026-12-08)

- TOOL-COLLAPSE-MULTI: `lean-refactor collapse` takes several `(d r)` pairs and builds once, like `rename`.
- CAP-PERF-SAMPLE: `cap`'s closing perf profile fails with "failed to process sample [Bad address]".
- CCG-SEED-RACE: a worktree dispatched while main builds fails to copy `.lake`.
- CCG-SANDBOX-STUBS: empty sandbox stub files get committed by an agent's `git add -A`.
- CCG-BRIEF-PRIVATE: `brief` accepts only `_private.…` names, not a private declaration's source name.
- CCG-GIT-MASK: the sandbox leaves a 0-byte read-only `.git/config.lock`; cc-guard's mask sweep must cover `.git`.
- CCG-TEST-HERMETIC: guard-test results depend on `/tmp/.git`.
- CCG-SEED-BOUND: the seed wait is bounded below the hook timeout and denies on expiry.
- CCG-PARSE-QUOTE: `<name>` inside single quotes is parsed as a redirection.
