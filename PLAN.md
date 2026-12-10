# Plan

Open work only; a done item is deleted here and recorded by its commit. Each piece names what it needs; a piece
whose needs are done can run beside any other such piece. Replaces `items.json` (whose history is in git
up to the commit that removed it).

## CALC-LEAN — rel_program proofs are Lean proofs over Core.Rel

Design: `doc/calc-lean.zh.typ`. Measured basis: `/data/tmp/CALC-LEAN/results.md` §11–§13; `L3.lean`, `L4.lean`.
Every piece goes to opus.

A rel_program theorem is a Lean theorem stated over `Core.Rel` (the `d.rel` names), proved by any Lean proof. The
program reaches the run path only through each definition's `d.den : ⟦d⟧ρ = d.rel …`; there is no per-theorem link.
So a migrated program can cite only migrated theorems, and the migration follows the import graph of `Rel/Programs`.

| id | piece                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         | needs  |
|----|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|--------|
| G1 | the remaining Rel `calc` rows become Lean `calc` text by one mechanism, not by hand. Mechanism landed: `rel_step` (032c4b0), emitter + `gates/apply.lean` (4a836d7); denotation-only defs printed by name, relatorLaws reads Lean theorems, emitter never overwrites a hand-written `X'` (merge of 03d9eed), importer scan from source modules (51ca4da), `rel_step` unfolds to a fixpoint and tries `Z·law`/`Z·conv` (abedb94); Cylinder, A6_7, A6_3, A7_7_TakeWhile migrated (abedb94). Rows still Rel calc, each with its reason: `/data/tmp/CALC-LEAN/G1/rest/report.md` ("Stronger statements"): hand-written `X'` that do not specialise, deliberate test fixtures. A delete patch moves the row's leading comment block above its `X'` (e22d1c8). Open: a comment on the deleted row's own lines is dropped with it (first case: S2_10 `domCompLe`) | e22d1c8 |
| L6 | the generator gives every relation definition a `d.rel` (L5 report: `fusion` blocked): a pair-test definition (`R`), a definition over parametric objects (`F`, `C`), the builtin rows `zip`/`elems`; a caller's `d.rel` reads its callee's `c.rel` instead of the inlined body (`Q.rel` from `moves.rel`); every `d.rel` typed at the whnf of its object types (`zipF.rel` at `List α`, not `Obj.El`)                                                                                                        | —      |
| M1 | migrate `Prelude/Source` (43 theorems); first, because every program imports it; a theorem blocked by a missing `.rel` waits for L6                                                                                                                                                                                                                                                                                                                                                                           | —      |
| M2 | migrate the programs that import only Prelude: `A1_*`–`A10_*` except those in M3, `S2_*`, `AllBy`, `AnyPull`, `Mss`, `Party` (split into parallel batches)                                                                                                                                                                                                                                                                                                                                                    | M1     |
| M3 | migrate `ListFix` (64; imports `A5_2`), `A2_6`, `A6_3`, `A6_7`, `A6_TreeTip`, `A7_7_TakeWhile` (import `A5_3`, `A5_5_Leaf`, `S2_30`)                                                                                                                                                                                                                                                                                                                                                                          | M2     |
| M4 | migrate `CylinderList`, `Cylinder`, `A5_5`, `A5_5_TypeFunctor` (import `ListFix`)                                                                                                                                                                                                                                                                                                                                                                                                                             | M3, L6 |
| L7 | delete CylinderList's wrapper theorems (`upN`, `downN`, `idN`, `upDom`, `downDom`, `upIdDom`, `nonEmptyComp`)                                                                                                                                                                                                                                                                                                                                                                                                 | M4     |
| L8 | delete the matcher in `Rel/Run/Lang/Embed.lean` (`calcMatch`, `lawInContext`, `unifyConv`, `dropCasts`, `siblingValuation`, helpers) and the old `Tm` theorem form                                                                                                                                                                                                                                                                                                                                            | M4     |

M2's batches run in parallel; inside M3 and M4 each file is its own piece once its imports are migrated (`ListFix`
needs only `A5_2`, so it can start as soon as `A5_2` lands).

```
M1 ─ M2 ─ M3 ─┬─ M4 ─┬─ L7
L6 ───────────┘      └─ L8
```

## 9.9 — companion derivations as rel_program calc

Rewrite the Lean derivations of freyd's companion as Rel calc, checked by rel. Both versions stay; freyd's
`AOP/A*.lean` proofs are not touched; no diagram exporter for now (owner D, 2026-11-26).
- Done: A6_7 star rows, takewhileMono, divSelfCompSelf, S2_10 domCompLe (a232e40); movesTotal (9.9b), setifyLax
  (9.9c, 8384488); lamLax, pEst prelude rows (9.9f partial, b45bf46).
- Left: A6_3 hyloLeOfPrefixed/hyloFixed (needs M3); CylinderList unionTotal, cpTotal, upDom/downDom;
  alpha713 (9.9e, book 7.13), collectEst (need M4); transLax (9.9g, needs T2). Lessons: `/data/tmp/9.9a`, `9.9d`,
  `9.9e`, `9.9f`, `9.9g` `lessons.md`.

## TRANS-SEED — trans without the nil seed

Decided Y (2026-12-08): `trans ≜ P(N(τ)) elems fold1(𝟙, zip N(cup))`, no `nil` for ∅; `transLax` restated
`P(N(S)) trans ⊑ trans N(P(S))` as a ~6-step calc; new rows `pSetify`, `setInv`, `cupLax`, three laws of
`zip N(cup)`, `tauLax`, `zipCupLax`, `joinLax`. Value changes only on sets mixing `[]` with non-empty rows. Unverified:
`P(N(τ))` runtime cost. Notes: `/data/tmp/9.9g/lessons.md`.
- T1: the new `trans` definition and its `#guard`s, value checked on the CylinderList tests (needs —).
- T2: the rows and the `transLax` calc (needs T1, M4).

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
- CCG-CAP-MOD: the cap rule (cc-guard `capRule`, `CcGuard/Guard/Text.lean:38`, a PreToolUse refusal of a background
  Bash not under `cap`) becomes a mod in `cc-guard/mods`: it runs the call under `cap` itself and answers it
  (`{result}`), not a refusal that costs a retry; never a rewrite of the `tool.call` input, which auto mode refuses.
