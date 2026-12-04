# PLAN-THM-E14 pieces 32/33 handoff (agent-a0c083325d4c29230)

## Done
- Cherry-picked a56f3b9 35a5292 b307369 cd5bf8e as c81881d 2764674 39dbeb7 c7ea69e; all green.
- `Rel/Lang/RowB/CellsMapBody.lean` holds the pos_eq lemmas (`compWith_pos_eq` turns the model's `Arr.pos T = .ok p`
  key into `⟨.pos, trivial, rfl⟩`, what `posB_builds` produces). No `split` on `2^63 ≤ nb`.

## Left
- Piece 32: append to CellsMapBody.lean the defs `cellsMapBody`, `tabCellsMap` and the theorem `cellsMapBody_builds`
  from /data/tmp/agy/split-tmp/pieces/32-cellsMapBody/draft.lean (lines 36-83). ADD the premise
  `(hZ : ∃ Z : Tab (.arr A) (.arr B), Tab.zero = .ok Z)` — `Runs.mapFoldB` (MapFoldB.lean) needs it for the else
  branch's `BranchRuns`, and `mapFoldB_builds` needs `Tab.zero = .ok Z` in the else case anyway.
- Piece 33: `cellsMapB_builds` (draft /data/tmp/agy/split-tmp/pieces/33-cellsMapB/draft.lean) via `funVR_builds`
  (PlanSpecLam 505-585, template memB_builds). The hZ premise propagates: `cellsMapB_builds` takes the same `hZ` and
  passes it to `cellsMapBody_builds` in its refine_3 (body builds) goal; its caller then needs it too.

## Open design point (blocks the iteT arms)
- `iteT_true_builds` needs the ELSE branch's `BranchRuns`, `iteT_false_builds` the THEN branch's (PlanSpecCross
  399/425; usage pattern PlanSpecLdivSel 1452-1479 and 1554-1574, PlanSpecCompSel 376-414, 510-531).
- `BranchRuns.funT` (PlanSpecBlocks 2062) proves it through `Runs.funT (Ts := [])` (2002), whose `ht` is
  `∀ m Us, AllGe m … → Typed m True (b Us)` — for EVERY m. Existing users' branches are closed `funT4 … R S B C`
  calls whose registers are all arguments.
- cellsMapBody's branches are plain do-blocks reading outer registers:
  - then: `prefixB .add n w` (Typed.prefixB needs `lv ≤ n, a`, PlanSpecPrefix 360), `cellsLayB n w …`,
    `repath B ".e" C.val`, `canonT ⟨n, X, …⟩` — reads n, w, T, lo, hi, C.val, X: Typed m fails for m above them.
  - else: `coreflB n X >>= mapFoldB A B · R` — `Typed.coreflBAny` holds for every m; `Typed.funTNS` gives
    mapFoldB's `Typed m (AllGe m)` for every m (body typing = the second bullet of `Runs.mapFoldB`'s proof;
    `hns` from `Pushes 2 body`: Pushes.typed arrCol + Pushes.lit + Pushes.call1 + Pushes.typed rest, Pushes.le;
    the throw arm by Pushes.throw). So `BranchRuns` of the else branch looks provable by a `BranchRuns.of`
    with `Runs` + `Typed ∀ m`; the THEN branch's does not, unless:
    (A) a `TypedE`-style variant (PlanSpecCat 358-505: "a captured register read before the instruction that types
        it", used by `Typed.mapBAny`) covers prefixB/cellsLayB/canonT's captured reads, or
    (B) `BranchRuns`/`Runs.funT` is weakened to need `ht` only at the m the iteFlat run uses (`BranchRuns.funT`
        itself only uses `Typed.iteFlat (m := 0)`; the ∀ m comes from `Runs.funT`'s tabsAt_regs step, which picks
        m = the register count n of the fresh function), or
    (C) the model `cellsMapBody` wraps the then branch as `funT [tables] …` so its reads become arguments.
  Check how 84683c9 ("Pre threaded through the Bld state (capture typing)") types captured reads in a `funT []`
  body before choosing; (C) changes EmitC and needs owner approval.
