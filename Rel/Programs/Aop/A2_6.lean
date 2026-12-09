import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA2_6
import Rel.Programs.Aop.A5_3

/-! # B&dM §2.6: the naturals `T = μ(N)`, `N(X) = 1 + X`, and three folds over them (`AOP/A2_6.lean`)

`zer = inl α`, `suc = inr α`; `addN(m) = ⦇[m, suc]⦈` (the book's `plus m`; `plus` is a builtin), `even = ⦇[t, flip]⦈`,
`geq = ⦇[zer, 𝟙 ∪ suc]⦈` (`0 ≥ n` iff `n = 0`; `suc m ≥ n` iff `n` is `k` or `suc k` with `m ≥ k`). Each row `…Alg` is
the fold's defining equation `α ⦇h⦈ = N(⦇h⦈) h` (`Tm.cata_cancel_den`); its uniqueness is `Tm.cataUP_den`. -/

-- not ported: nat_fold_spec (Freyd.Alg.Nat.nat_fold_spec, 02-categories.typ:49): an `↔` over an arbitrary initial algebra `I` of `1 + X`; Rel has the one `μ(N)`, whose two halves are `Tm.cata_cancel_den` and `Tm.cataUP_den`

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopA5_3 in
rel_program aopA2_6 where
    obj N(X) = 1 + X
    obj T = μ(N)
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

    -- the book's `plus m zero = m`, `plus m (succ n) = succ (plus m n)`: `addAlg` on each summand of `N(T)`
    theorem addZer(m : 1 ⟶ T) : zer addN(m) = m := calc
      zer addN(m)
        = := ≜ zer
      inl α(N(T), T) addN(m)
        = := addAlg(m)
      inl N(addN(m)) [m, suc]
        = := juncComp(𝟙 inl, addN(m) inr, [m, suc])
      inl [𝟙 inl [m, suc], addN(m) inr [m, suc]]
        = := u1Junc(𝟙 inl [m, suc], addN(m) inr [m, suc])
      𝟙 inl [m, suc]
        = := ≜ zer
      inl [m, suc]
        = := u1Junc(m, suc)
      m

    theorem addSuc(m : 1 ⟶ T) : suc addN(m) = addN(m) suc := calc
      suc addN(m)
        = := ≜ suc
      inr α(N(T), T) addN(m)
        = := addAlg(m)
      inr N(addN(m)) [m, suc]
        = := juncComp(𝟙 inl, addN(m) inr, [m, suc])
      inr [𝟙 inl [m, suc], addN(m) inr [m, suc]]
        = := u2Junc(𝟙 inl [m, suc], addN(m) inr [m, suc])
      addN(m) inr [m, suc]
        = := u2Junc(m, suc)
      addN(m) suc

    -- `even zero = true`, `even (succ n) = not (even n)`
    theorem evenZer : zer even = {(∗,t)} := calc
      zer even
        = := ≜ zer
      inl α(N(T), T) even
        = := evenAlg
      inl N(even) [{(∗,t)}, flip]
        = := juncComp(𝟙 inl, even inr, [{(∗,t)}, flip])
      inl [𝟙 inl [{(∗,t)}, flip], even inr [{(∗,t)}, flip]]
        = := u1Junc(𝟙 inl [{(∗,t)}, flip], even inr [{(∗,t)}, flip])
      𝟙 inl [{(∗,t)}, flip]
        = := ≜ zer
      inl [{(∗,t)}, flip]
        = := u1Junc({(∗,t)}, flip)
      {(∗,t)}

    theorem evenSuc : suc even = even flip := calc
      suc even
        = := ≜ suc
      inr α(N(T), T) even
        = := evenAlg
      inr N(even) [{(∗,t)}, flip]
        = := juncComp(𝟙 inl, even inr, [{(∗,t)}, flip])
      inr [𝟙 inl [{(∗,t)}, flip], even inr [{(∗,t)}, flip]]
        = := u2Junc(𝟙 inl [{(∗,t)}, flip], even inr [{(∗,t)}, flip])
      even inr [{(∗,t)}, flip]
        = := u2Junc({(∗,t)}, flip)
      even flip

    -- `0 ≥ n` iff `n = 0`; `suc m ≥ n` iff `m ≥ k` and `n` is `k` or `suc k`
    theorem geqZer : zer geq = zer := calc
      zer geq
        = := ≜ zer
      inl α(N(T), T) geq
        = := geqAlg
      inl N(geq) [zer, 𝟙 ∪ suc]
        = := juncComp(𝟙 inl, geq inr, [zer, 𝟙 ∪ suc])
      inl [𝟙 inl [zer, 𝟙 ∪ suc], geq inr [zer, 𝟙 ∪ suc]]
        = := u1Junc(𝟙 inl [zer, 𝟙 ∪ suc], geq inr [zer, 𝟙 ∪ suc])
      𝟙 inl [zer, 𝟙 ∪ suc]
        = := ≜ zer
      inl [zer, 𝟙 ∪ suc]
        = := u1Junc(zer, 𝟙 ∪ suc)
      zer

    theorem geqSuc : suc geq = geq (𝟙 ∪ suc) := calc
      suc geq
        = := ≜ suc
      inr α(N(T), T) geq
        = := geqAlg
      inr N(geq) [zer, 𝟙 ∪ suc]
        = := juncComp(𝟙 inl, geq inr, [zer, 𝟙 ∪ suc])
      inr [𝟙 inl [zer, 𝟙 ∪ suc], geq inr [zer, 𝟙 ∪ suc]]
        = := u2Junc(𝟙 inl [zer, 𝟙 ∪ suc], geq inr [zer, 𝟙 ∪ suc])
      geq inr [zer, 𝟙 ∪ suc]
        = := u2Junc(zer, 𝟙 ∪ suc)
      geq (𝟙 ∪ suc)

end Rel.Programs
