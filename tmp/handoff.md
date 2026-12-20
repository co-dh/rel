# DEN-G5 handoff

## Done (commits on worktree-agent-a1cfb7e7845dbd21e)
- 93cfd2b (a): a call whose argument is a value expands at its instance (`Tm.isVal`, rule L); `cutDiv` then frames
  its divisions, the numerator bounded by the universe (`Tm.compId`). objVars a₁ b₁ a₂ b₂ d₀ d₁ d₂ run.
- 68dd06d: `Tm.closeUnit` (the unit case of `closeOne`) at every `arg`: fold seeds `ran(inl)` (fold1) and
  `ran(⊤ ≫ …)` from `1` run. 18 rows run; TestFixCata, Prefix, FoldsLifted green.
- FoldsLifted pin rewritten from real output (pF: DEN-INT1's lift message).

## (b) DEN-ROWS (worktree-agent-abb54fdd8c17b6a9c)
- nil: covered (DEN-T3 4daa09a, `Prim.den_nilRow`). star: covered (e056543, `Prim.den_starRow`).
- loop: NOT covered (its handoff lists loop, foldI, merge, thinL, est, inits, τ, sum as left).

## (c) fixpoints.f
- Not the Λ leaf of `s` (`μX. B.U ≫ (s ⊔ X)` runs). The failing leaf is the foldr seed `ran(⊤(ran⟨𝟙,𝟙⟩))` of
  cat's prelude definition, which reify expands: DEN-ROWS (cat, e056543).

## (d) Remaining red rows (log /data/tmp/job/deng5-all-4.log), by the word reify expands
- DEN-ROWS covered: star (fixpoints rs rcs rsc rx), cat (fixpoints.f, tardy.pens), snoc (Detab B C, Arith.As,
  kernT68.f4), nil (Arith.ds), concat (kernRows5 c1), filter (kernRows5 a1 a3), tails (kernRows5 c3 hF),
  prefix/suffix (kernT68 pr su).
- DEN-ROWS left: inits (kernRows5 i1 c2), loop (kernT9 l1 l2), merge (kernT9 m1 m2 m4 m5 m6), est (tardy.chosen,
  Paragraph.s), knapsack kept knap specFold specSeq, Paragraph para steps (nil τ loop snoc filter sum merge thinL est).
- DEN-INT1 fam: objVars.dF, arithLifted.fF, listsLifted.fF, TestLiftDiv rdK ldK sdK rdBody rdMix, wumpus.nx,
  chess (lift messages, pins stale at base), foldsLifted pF.
- Reify gaps (row laws): TestFrameText.days (ymdDen), TestLPlus back lcost (graph).
- Detab.Compile was green at 4fa4c56: B, C needed keys and ran the build; with closeUnit they run the plan and meet
  snoc's expansion. Green again once DEN-ROWS' snoc row lands.
