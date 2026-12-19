module


@[expose] public section

/-! # The cylinder on `Tuple` of freyd §7.4 (`AOP/A7_4_CylinderPaths.lean`), in Rel: no row ported

The only row is the lax naturality of `cataGen`, a square between two instances of the relator `tupleP n` (fixed-length
tuples `dTuple k A`) and `powerRel (list R)`. Rel has no relator parameter, no fixed-length tuple object and no closed
`powerRel` (see `A5_4`). -/

-- not ported: cataGen_lax_natural (Freyd.Alg.RelSet.Tuple.cataGen_lax_natural, 10-appendix.typ:324): states a square of the relators `tupleP n` and `powerRel (list R)` over the tuple object `dTuple`; Rel has no fixed-length tuple object and `powerRel` has no closed term
