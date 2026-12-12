module

public import Rel.Kernel.Asc

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `join1`, a fused kernel for `R ≫ S` when no two rows of `S` share a key (owner approval 2026-12-12, KJOIN1 "J",
`doc/rel-architecture.zh.typ` §4): over the concatenation of `R`'s middle column and `S`'s, the pairs of rows that
meet, `R`'s row ascending. A key that repeats among `S`'s rows is not an error but the answer `none`, on which the
caller takes the general path (`kasc ≫ kseen`); `Tab.comp1` (`Rel/Run/Comp.lean`) is the composition that
chooses it. Equality is `kasc`'s, every column's order code (`ascCol`), as for `kseen`. -/

namespace Rel.Kernel
open Enc

/-- **The one-to-one join kernel**: over the `N` rows of the columns `es`, each an `AscKey` beside its column, read
as `kasc` reads it (`ascCol`), rows `[0, n)` from `R` and `[n, N)` from `S`. Where no two `S` rows share a key,
`some (k, iR, iS)`: the `k` pairs `(i, j)` of an `R` row `i` and the `S` row `n + j` with its key, `i` ascending,
as `wordsFoR` of the `i`s and of the `j`s; else `none`. A key is a row's order codes across `es`. The first column
that does not read is the error, `ascCol`'s text after its place in `es`; then `n > N`. -/
@[extern "qlean_k_join1"]
def kjoin1 (N n : USize) (es : @& List (AscKey × Enc)) : Except String (Option (Nat × Enc × Enc)) := do
  let ks := (← es.zipIdx.mapM fun (c, i) => (·.2) <$> (ascCol N c).mapError (s!"join1: es[{i}]: " ++ ·)).flatten
  unless n ≤ N do throw s!"join1: {n} R rows past the {N} rows"
  let key := fun i => ks.map (·[i]?.getD 0)
  let sk := (List.range' n.toNat (N.toNat - n.toNat)).map key
  if sk.Nodup then
    let ps := (List.range n.toNat).filterMap fun i => (sk.idxOf? (key i)).map (i, ·)
    pure (some (ps.length, wordsFoR (ps.map (·.1.toUInt64)).toArray, wordsFoR (ps.map (·.2.toUInt64)).toArray))
  else pure none

end Rel.Kernel
