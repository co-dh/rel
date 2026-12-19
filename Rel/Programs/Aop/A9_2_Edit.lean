module


@[expose] public section

/-! # Laws of AOP §9.2 edit distance (`AOP/A9_2_Edit.lean`): no row ported

Not ported: `editDropTgt`, `dropTgtLe`, `editTailSnd`, `editSuffixRight`, `editSuffixLeft`, `editVrecip`, `editV`,
`editThinCondition`: each rests on `Rel.Lang.editStep`/`dropStep` read as host functions (`foldrDen_fun`) and an
induction over `suffix`; `F_obj`, `edit_cata`, `length_cata`, `R_eq`, `V_eq` (definitions);
`editFn_dropTgt_of_eq`, `mle_head_column` (host functions); `α_pres_R`, `edit_mono` (`cons` is not monotone on
the wrapping `Int64` lengths); `edit_branch`, `edit_body_split` (`powerRel` at a relation). Their proofs stay in `Rel.Lang.Laws.AopA9_2_Edit`. -/
