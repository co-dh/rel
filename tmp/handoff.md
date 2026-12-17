# GEN-RC1 handoff

## Done
- #3 (399f39d): #rel_compile linear in a list literal's length. offVocab (Rel/Lang/RelAttr.lean:153) read a let body by
  `instantiate1 v`, 2^depth reads of the nested `have` chunks Lean makes of a literal over 32 elements; now read under
  withLetDecl. RelCompile.tup (Rel/Lang/RelCompile.lean:145) reads a let body with its value. TestFusedM is the
  rel_module port (300/2400-element guards). n=300 builds in 3 s (was >600 s). All 79 importers of RelAttr/RelCompile
  build green (job rc-imp).
- #2 dropped by the coordinator (GEN-T2).

## Left
- #1 converse of a prelude definition. Cause chain: Rel/Lang/RelCompile.lean:518 drops theorems, so Elab.convs
  (Rel/Run/Lang/Elab.lean:2948) of the Lean prelude is empty (Prelude/Lean.lean:197 promises a permConv that does not
  exist); the call gets the derived converse (Expand.lean:683 convOf), convTm throws on a fold, and Expand.lean:1193
  makes the definition a pair test silently (`prog.v1 : Decl`). Open design point: where the theorem `perm° = perm`
  lives (progLinter wants a calc in a rel_module; certify re-elaborates a `by lemma` against the den goal), and
  Expand.lean:682 reads only nullary self-converses (`ordered(Q)°` needs the pattern widened). The general rule: a
  typed definition whose build fails should be an error naming the converse, not a pair test.
- #4-#7 (frame stat/cast/⊥): rows are in master's TestFrameColsT/TestFrameStatT (commits 9e817a1, 8bf1c91), not in
  this branch's base a12fd12; needs a rebase onto master first.
- den of a literal over ~150 elements: simp maxRecDepth in proveDens (RelCompile.lean:720); not fixed.

## Anchors
- TSV: /data/tmp/sd-port/GEN-RC1.tsv
