# v4.36 hT default (AnyPull/AllBy/Mss) — checkpoint

- Merged 6a38a8e (ff). Imports of the three modules built in this worktree.
- `hT` is the auto-param of `Tm.corefl_tab`/`Tm.simple_tab` (Rel/Lang/Laws/Map.lean 59-87), default `rows_decide`
  (Map.lean 50-55). Its simp never rewrites with `Gen.atom_get`: unify fails on
  `@Arr.get ?t ?n (@Prod.fst (Arr ?t ?n) Bool (Gen.atom ?t ?n ?ws ?hw)) ?i` vs
  `@Arr.get i64 (ofNat 2) (@Prod.fst (Vals (Obj.atom i64) (ofNat 2)) Bool (Gen.atom …)) (Fin.cast … i)`
  (the `Vals` comes from unfolding `Gen.relV`). Then `decide +kernel` gets stuck in `Enc.get`.
- `Vals (.atom .i64) n = Arr .i64 n` holds by `with_reducible rfl`, so the failure is elsewhere in that unification.
- Probe module (do not commit): Rel/Programs/HdProbe.lean.
