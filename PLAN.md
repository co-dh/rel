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

| id | piece                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               | needs  |
|----|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|--------|
| L1 | `≫` in `Rel.Core`, notation for Mathlib `∘r`                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        | —      |
| L2 | primitive laws (`L.den`, …) restated at every object, `Obj.inst σ …` included, so `simp` fires; the missing `Core.Rel` laws (`sumMapJunc`, `inlJunc`, `inrJunc`, `juncComp`); `@[gcongr]` on `comp_mono`, `rprodMap_mono`, `recip_mono`, `MonoRelator.map_mono`, plus `junc_mono`; `simp only [Relation.comp_assoc]` as the normaliser (results.md §13)                                                                                                                                                                                                             | —      |
| L3 | generator emits per definition `d`: `d.rel` (a `Core.Rel` def) and `d.den : ⟦d⟧ρ = d.rel …` by `simp only` over the primitive laws and earlier `den`s (decision F); `d.rel` takes the theorem variables it reads as parameters; a functor `d` also gets `d_mono` (`@[gcongr]`); `N.rel` an `abbrev` of `listRelator.map` with `N_comp`/`N_id`; folds, `Λ` and prim rows (`moves`, `trans`, `union`, `P`, `est`, `elems`, `cp`, `zip`) get a proved `den`, not `simp`; every named definition stays a `Tm.call` node so `simp` meets it (today `F`, `R` are inlined) | L1, L2 |
| L5 | a rel_program theorem is stated over `Core.Rel` and proved by any Lean proof; the old `Tm` form still checks until L8                                                                                                                                                                                                                                                                                                                                                                                                                                               | L3     |
| M1 | migrate `Prelude/Source` (43 theorems); first, because every program imports it                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     | L5     |
| M2 | migrate the programs that import only Prelude: `A1_*`–`A10_*` except those in M3, `S2_*`, `AllBy`, `AnyPull`, `Mss`, `Party` (split into parallel batches)                                                                                                                                                                                                                                                                                                                                                                                                          | M1     |
| M3 | migrate `ListFix` (64; imports `A5_2`), `A2_6`, `A6_3`, `A6_7`, `A6_TreeTip`, `A7_7_TakeWhile` (import `A5_3`, `A5_5_Leaf`, `S2_30`)                                                                                                                                                                                                                                                                                                                                                                                                                                | M2     |
| M4 | migrate `CylinderList`, `Cylinder`, `A5_5`, `A5_5_TypeFunctor` (import `ListFix`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   | M3     |
| L7 | delete CylinderList's wrapper theorems (`upN`, `downN`, `idN`, `upDom`, `downDom`, `upIdDom`, `nonEmptyComp`)                                                                                                                                                                                                                                                                                                                                                                                                                                                       | M4     |
| L8 | delete the matcher in `Rel/Run/Lang/Embed.lean` (`calcMatch`, `lawInContext`, `unifyConv`, `dropCasts`, `siblingValuation`, helpers) and the old `Tm` theorem form                                                                                                                                                                                                                                                                                                                                                                                                  | M4     |

M2's batches run in parallel; inside M3 and M4 each file is its own piece once its imports are migrated (`ListFix`
needs only `A5_2`, so it can start as soon as `A5_2` lands).

```
L1 ─┐
    ├─ L3 ─ L5 ─ M1 ─ M2 ─ M3 ─ M4 ─┬─ L7
L2 ─┘                               └─ L8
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
