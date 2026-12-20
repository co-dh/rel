# DEN-G5 handoff

## Done (commits on worktree-agent-a1cfb7e7845dbd21e)
- 93cfd2b, db4667d (a): a call expands at its instance when each argument is read at most once or is closed
  (`Tm.closed`: no keys, no free variable, one share slot however often copied; moved from `Expand.closed` to
  Tm.lean beside `Tm.dem`/`Tm.fv`); `cutDiv` then frames its divisions, both operands bounded by the universes
  (`Tm.compId`), so `R° \ 𝟙` and `𝟙 / R` both run. objVars a₁ b₁ a₂ b₂ d₀ d₁ d₂ e₁ e₂ run (e₁: closed non-value
  argument; e₂: `𝟙 / R`), each pinned.
- 68dd06d: `Tm.closeUnit` (the unit case of `closeOne`) at every `arg`: an argument from `1` that needs keys runs
  at the one key. 18 rows run; TestFixCata, Prefix green.
- 767af6f + this commit: FoldsLifted, Wumpus.Compile pins from real output (DEN-INT1's lift message); both green.

## Regression to merge around
- Detab.Compile was green at 4fa4c56; B and C needed keys there and ran the build. With closeUnit they run the plan
  and meet reify's expansion of `nil`/`snoc`. Expected green once DEN-ROWS' nil/snoc rows land: NOT verified,
  the trial merge of worktree-agent-abb54fdd8c17b6a9c conflicts in Den.lean, Plan.lean, PreludeRows.lean,
  RelCompile.lean (aborted). Same mechanism, modules already red at base: Selsort.C, Quicksort.C, Blocks Q…plan,
  TestHylo.L3, Arith.As (nil, perm's cat expanded).
- Sweep: MODS (30) + every module of AllPrograms (bench modules left out), against 4fa4c56's Plan.lean
  (/data/tmp/job/deng5-base-2.log, deng5-all-5.log). No other row went from running to failing.

## (b) DEN-ROWS coverage
- nil (4daa09a), star (e056543) covered; loop NOT covered (its Left list: loop, foldI, merge, thinL, est, inits, τ,
  sum).

## (c) fixpoints.f
- The Λ leaves of `s` run. The failing leaf is in cat's prelude expansion (`outr ≫ outl° ⊓ outl ≫ foldr …`, the
  lazy `outl°`), which reify writes instead of the row: DEN-ROWS (cat, e056543).

## (d) Every row of the sweep (/data/tmp/deng5/pdall5.txt)
- same (904) and DIFF keys=false (760): the plan runs, `plan_den` covers it.
- DIFF keys=true (77 distinct): all G. The build writes a universe (`uni ≫`, `ran⟨uni, ⊤uni⟩ ≫`) the source does
  not, so the plan is keyed (built, not run; an output-whole use errors). By design (owner G/T), no fix: TestSum.jc,
  literals.a, fixpoints s d e sde, listsLifted f₀ f₁, Arith D euclid first modB modLt op, jobshop fin bef bad,
  blocks s₀ prec, Edit cpy del ins ne, knapsack s p, kernMap/TestHylo kids, kernT45 lr lw, companyParty guestsBest
  cMaxR guestsSet, Paragraph.white, chess rt K b, lists y pm sq mg G o1 o2 o9 d e' dc ec f v1 v2, Domino swap face
  stay turn rot hit1, Detab h k tc count, tardy.bmax, fixFold.wrap, powerDefinition lhs rhs, estConv (14 rows).
- no s (140 distinct), by the reify message:
  - DEN-INT1 fam: wumpus.nx, foldsLifted.pF, chess Wb Pinb Ω j W₁ Pin₁ mate m, objVars.dF, arithLifted.fF,
    listsLifted.fF, TestLiftDiv rdK ldK sdK rdBody rdMix.
  - DEN-ROWS row laws (comparisons, length guard, zip, graph): OddEvenJump spec0-11 prog0-11 (≤), Mss x*/y*/z*/small*
    (≤), Domino up/*Spec (≤) and *Domino ySafe (length), Orders pLt pGt pLtEq (<), tex.spec and Detab blanks H D
    xDetab xEntab pEntab qEntab yEntab dRound (length), Edit spec₁ (length) Dmle₁ (zip), TestLPlus back lcost
    (graph), kernT68.pF (lift).
  - reader gaps: complement ᶜ (foldsLifted q qF q₀ q₁ q₂, TestLiftDiv rdRows ldRows sdRows), ymdDen
    (TestFrameText.days), literal columns (sudokuac.sol), simp leaves rpair (sudokupc K₀ K s'), Eq (chs d6 d7),
    corefl (lists.zp), estDen (lists.o10).
  - no Lean definition to read (text programs): TestRelCompile prog1 prog2 Opened, TestFusedM, TestSchema.Twice,
    kernT45 zp zm.
- DEN-NAT9 counts: none fail (Detab tc/count are G, keyed).
