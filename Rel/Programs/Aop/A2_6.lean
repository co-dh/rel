import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA2_6

/-! # B&dM §2.6: the naturals `T = fix(N)`, `N(X) = 1 + X`, and three folds over them (`AOP/A2_6.lean`)

`zer = inl α`, `suc = inr α`; `addN(m) = ⦇[m, suc]⦈` (the book's `plus m`; `plus` is a builtin), `even = ⦇[t, flip]⦈`,
`geq = ⦇[zer, 𝟙 ∪ suc]⦈` (`0 ≥ n` iff `n = 0`; `suc m ≥ n` iff `n` is `k` or `suc k` with `m ≥ k`). Each row `…Alg` is
the fold's defining equation `α ⦇h⦈ = N(⦇h⦈) h` (`Tm.cata_cancel_den`); its uniqueness is `Tm.cataUP_den`. -/

-- not ported: nat_fold_spec (Freyd.Alg.Nat.nat_fold_spec, 02-categories.typ:49): an `↔` over an arbitrary initial algebra `I` of `1 + X`; Rel has the one `fix(N)`, whose two halves are `Tm.cata_cancel_den` and `Tm.cataUP_den`

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program aopA2_6 where
    obj N(X) = 1 + X
    obj T = fix(N)
    obj B = {f,t}
    zer : 1 ⟶ T ≜ inl α(N(T), T)
    suc : T ⟶ T ≜ inr α(N(T), T)
    addN(m : 1 ⟶ T) : T ⟶ T ≜ ⦇[m, suc]⦈
    flip : B ⟶ B ≜ {(f,t),(t,f)}
    even : T ⟶ B ≜ ⦇[{(∗,t)}, flip]⦈
    geq : T ⟶ T ≜ ⦇[zer, 𝟙 ∪ suc]⦈
    theorem addAlg(m : 1 ⟶ T) : α(N(T), T) addN(m) = N(addN(m)) [m, suc] by Rel.Lang.Tm.cata_cancel_den
    theorem evenAlg : α(N(T), T) even = N(even) [{(∗,t)}, flip] by Rel.Lang.Tm.cata_cancel_den
    theorem geqAlg : α(N(T), T) geq = N(geq) [zer, 𝟙 ∪ suc] by Rel.Lang.Tm.cata_cancel_den

end Rel.Programs
