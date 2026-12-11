# GEN3 handoff

## Done
- Piece 1: every emitted def X has `X.eq_rel`; all GEN_PROGS green (make gen-lean rc=0, /data/tmp/g3/gl14.log).
- isCall (Embed.lean): a call prints as its callee only where callDen rewrites it, else its body.
- CylinderList in GEN_PROGS; CylinderListLean.lean generated, green incl. alpha713 (e1be2be).
- HomLit: band 1+i64 universe (opt_get, optV_rowsOf, uni_band, corefl_inl_mem/nmem, corefl_inr_none/run, uniBandOf);
  elabText resolves a choice between Rel.Prog's and another Rel namespace's notation to Rel.Prog's.
- HomPrelude.lean deleted (nothing imports it).

## Left
- Piece 2 (uniVar): not implemented; isCall prints CylinderList's fold1 calls inline (den-faithful).

## Errors seen
- elabText ambiguity: Rel.Core.Rel's scoped `≫` is active (open scoped) where lean rows are proved.
