import Rel.Programs.Prelude
import Rel.Programs.ListFix
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.EstPoly

/-! # Shortest paths on a cylinder, the list version

B&dM §7.4 pp.179-183 (freyd `diag/allegory-appendix.typ:120-464`): the book's own carriers. `N` is the array `[ ]` (its
length is `n`), `L = fix(NE(A))` with `NE(A, X) = A + (A×X)` the non-empty list `list⁺`, `P` the Egli-Milner relator of
`listFix`. A column is `[N]`, a path is `fix(NE(N))`, the candidate paths into a row are a set `[fix(NE(N))]`; `up`,
`down` and `P` are `listFix`'s. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.listFix in
rel_program cylinderList where
    obj N = 0…40                                                       -- the squares and their sums, non-negative
    obj NE(A, X) = A + (A×X)                                           -- F(A,X) = A + A×X, p.179

    moves : [α] ⟶ [[α]] ≜ Λ(up ∪ 𝟙 ∪ down)                             -- NA ⟶ PNA, p.180: the set {up x, x, down x}
    union : [[α]] ⟶ [α] ≜ Λ(∋ ∋)                                       -- PPX ⟶ PX
    trans : fix(NE([α])) ⟶ [[α]] ≜ ⦇F(τ), zip F(cons setify)⦈          -- PNX ⟶ NPX, p.180: component k = the set of k-th components
    zipF : NE([α],[β]) ⟶ [NE(α,β)] ≜ [F(inl), zip F(inr)]              -- F(NA,NB) ⟶ N F(A,B), p.181, `zip = 𝟙 + zip'`
    cp : NE(α,[β]) ⟶ [NE(α,β)] ≜ Λ(NE(𝟙,∋))                            -- Λ(F(𝟙,∋)), p.126, 181
    al : NE(α,fix(NE(α))) ⟶ fix(NE(α)) ≜ α(NE(α,fix(NE(α))), fix(NE(α)))   -- α = [τ, cons], p.179
    gen : NE([α],[[fix(NE(α))]]) ⟶ [[fix(NE(α))]] ≜ NE(𝟙, moves trans F(union)) zipF F(cp E(al))   -- p.181, (7.10)
    genFold : fix(NE([α])) ⟶ [[fix(NE(α))]] ≜ ⦇gen⦈                    -- L(NA) ⟶ N(P(LA)), p.182
    paths : fix(NE([α])) ⟶ [fix(NE(α))] ≜ genFold setify union         -- p.182
    cost : fix(NE(N)) ⟶ N ≜ ⦇𝟙, plus⦈
    R : fix(NE(N)) ⟶ fix(NE(N)) ≜ cost ≤ cost°                         -- p.179: a path is R-below another when it costs no more
    Q : NE([N],[fix(NE(N))]) ⟶ [fix(NE(N))] ≜ NE(𝟙, moves trans F(est(R))) zipF F(al)   -- p.183
    qFold : fix(NE([N])) ⟶ [fix(NE(N))] ≜ ⦇Q⦈

    /- The run of the book on the columns `1 2 3 4` and `5 6 7 8` (m = 2, n = 4, p = 3). -/

    obj K = {a}
    x : K ⟶ [[N]] ≜ {(a,[1 2 3 4] [5 6 7 8])}
    y : K ⟶ [[N]] ≜ {(a,[[5 6 7 8]])}
    row : K ⟶ [N] ≜ {(a,5 6 7 8)}
    test row moves trans = {(a,[5 6 8] [5 6 7] [6 7 8] [5 7 8])}
    test y qFold = {(a,[5] [6] [7] [8])}
    test x genFold = {(a,[[1 5] [1 6] [1 8]] [[2 5] [2 6] [2 7]] [[3 6] [3 7] [3 8]] [[4 5] [4 7] [4 8]])}
    test x paths = {(a,[1 5] [1 6] [1 8] [2 5] [2 6] [2 7] [3 6] [3 7] [3 8] [4 5] [4 7] [4 8])}
    test x qFold = {(a,[1 5] [2 5] [3 6] [4 5])}
    test x qFold setify est(R) = {(a,1 5)}
    test x qFold setify est(R) cost = {(a,6)}
    test x paths est(R) = {(a,1 5)}
    test x qFold setify est(R) ⊑ x paths est(R)
    c : K ⟶ [[fix(NE(N))]] ≜ y genFold
    w : K ⟶ NE([N],[[fix(NE(N))]]) ≜ ⟨x at(0), c⟩ inr
    test w NE(𝟙, F(est(R))) Q ⊑ w gen F(est(R))

end Rel.Programs
