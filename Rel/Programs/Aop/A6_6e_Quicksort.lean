module


@[expose] public section

/-! # Laws of B&dM §6.6 quicksort (`AOP/A6_6e_Quicksort.lean`): no row ported

Not ported: `joinPerm`, `checkPerm`, `splitBase`, `permIff`, `check'Iff`: each reads `perm` as `List.Perm` (an
induction over the fold `perm`) and `check'` pointwise; no point-free law states `perm`'s algebra. Their proofs stay in `Rel.Lang.Laws.AopA6_6e_Quicksort`. -/
