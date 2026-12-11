# GEN3 handoff (agent-a7871fc6db0b7cb36)

## Done (committed)
- c1 be30350: Gen.range universe prints `range lo hi` (Embed.univ), proved by uni_run / uni_range_run (HomLit) and Gen.range_get (DfnLaw).
- c2 e1fcfe5: a call of a printed def passes every parameter of its den; a universe the call fixed is read off the call body
  (Embed.tm call branch, where-helpers callArgs/meet; meet steps over an inserted `Tm.comp (Tm.uni …) R`). Detab S green.
- e0f4f30: HomLit.uni_comp takes Y : _root_.Rel A.El β (a den term's Rel).
- df5423c: merged 4807150 (FIXM). Makefile takes master's per-program gen-lean, CylinderList appended to GEN_PROGS;
  HomLit.elabText is master's (activateScoped).

## Left
- Full make gen-lean run, per-program eq_rel green/total, lean-theorem counts.
- CylinderList: Gen.arrV literal in relVLit/rowsOf; alpha713; generated module must replace the pilot (stash 217b1bf "g3-cyl-wip").
- Delete Rel/Lang/HomPrelude.lean after an index check of its readers.
- Detab non-universe reds: Row.«<»/Row.mod vocabulary (GENA may have added them), R.eq_rel Obj.long vs Obj.atom .i64,
  blanks.eq_rel prints (A) for a def with none.
- Delete tmp/T*.lean, tmp/DetabLean.lean, tmp/SudokuACLean.lean.

## Anchors
- Rel/Run/Lang/Embed.lean: def module, tm (call branch), univ.
- Rel/Lang/HomLit.lean: uni_run, uni_range, uni_range_run, uni_comp, uniRangeOf, elabText.
- Emit test copies: /data/tmp/g3emit; logs /data/tmp/g3/*.log.

## Update (after 5a40387 and the JobShop/SudokuPC commit)
- Done: arrV_rowsOf (Prefix/Selsort/Quicksort green); corefl_conv + printer drops prodUni dom guard (JobShop, SudokuPC green).
- Left: CylinderList cost/R/Q/qFold/x/y/row/c/w + alpha713 (192) + fusion' rows (528-536).
  Cause: meet's strip lets a call print as fold1 𝟙 step while the den restricts the accumulator pair
  ⟨fst ≫ range 0 40, snd ≫ uni(optV)⟩ before the inl/inr branch (input [50]: printed inr 50, den nothing).
  Fix: uniVar slot in fold1 (Elab uniPart for variable objects), univ/HomLit case for Gen.optV, drop strip.
- Scratch to delete: tmp/T*.lean, tmp/DetabLean.lean, tmp/SudokuACLean.lean; stash "g3-cyl-wip".
