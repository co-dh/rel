import Rel.Programs.Prelude
import Rel.Programs.ListFix
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.EstPoly
import Rel.Lang.Laws.AopA6_TreeTip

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

    /- The laws `fusion` cites (p.182-183), each by its lemma. `lamLax`: `Λ(φ)` is lax natural from `G` to `P(S)`
       (`setify` at `φ = ∋`, `moves` at `φ = up ∪ 𝟙 ∪ down`); `pEst`: the cheapest of the rows' cheapest; `alpha713`:
       (7.13) at both summands of `α`; `neLax`: lax fusion of `⦇w, S⦈` on `fix(NE(A))`; `neComp`: `NE(𝟙,−)` is a functor,
       as the curried `C(X) = [N] + ([N]×X)`, where `gmapComp` puts one relation at every position. -/

    obj C(X) = [N] + ([N]×X)
    -- listFix's `P` again: an imported pair-test constant is refused in a theorem row ("`P` is tested on the pairs it compares, not run")
    P(S : α ⟶ β) : [α] ⟶ [β] ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°
    theorem lamLax(G : γ ⟶ α, φ : α ⟶ β, ψ : γ ⟶ δ, S : δ ⟶ β) if dom(Λ(ψ)) = 𝟙, G φ ⊑ ψ S, G° ψ ⊑ φ S° then G Λ(φ) ⊑ Λ(ψ) P(S) by Rel.Lang.Tm.lamLax_den
    theorem movesLax(S : α ⟶ β) : F(S) moves ⊑ moves P(F(S)) by Rel.Lang.Tm.movesLaxP_den
    theorem pEst(S : α ⟶ α) if S S ⊑ S then P(est(S)) est(S) ⊑ union est(S) by Rel.Lang.Tm.pEst_den
    theorem transLax(S : α ⟶ β) : P(F(S)) trans ⊑ trans F(P(S)) by Rel.Lang.Tm.transLax_den
    theorem zipFLax(S : β ⟶ γ) : NE(𝟙,F(S)) zipF ⊑ zipF F(NE(𝟙,S)) by Rel.Lang.Tm.zipFLax_den
    theorem alpha713 if NE(𝟙,R) ⊑ al R al° then NE(𝟙,est(R)) al ⊑ cp E(al) est(R) by Rel.Lang.Tm.alpha713_den
    theorem neLax(w : α ⟶ β, S : α×β ⟶ β, w' : α ⟶ γ, S' : α×γ ⟶ γ, T : γ ⟶ β) if NE(𝟙, T) [w, S] ⊑ [w', S'] T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.neLax_den
    theorem neComp(A : α ⟶ β, B : β ⟶ γ) : C(A) C(B) = C(A B) by Rel.Lang.Tm.gmapComp_den(C)

    -- `fusion` (p.183), `T = F(est(R))`. It starts at `Q`'s body:
    -- a step `:= ≜ Q` from `NE(𝟙, F(est(R))) Q` times out at `whnf` (200000 heartbeats)
    theorem fusion if NE(𝟙,R) ⊑ al R al°, R R ⊑ R then NE(𝟙, F(est(R))) NE(𝟙, moves trans F(est(R))) zipF F(al) ⊑ gen F(est(R)) := calc
      NE(𝟙, F(est(R))) NE(𝟙, moves trans F(est(R))) zipF F(al)
        = := neComp(F(est(R)), moves trans F(est(R)))
      NE(𝟙, F(est(R)) moves trans F(est(R))) zipF F(al)
        ⊑ := movesLax(est(R))
      NE(𝟙, moves P(F(est(R))) trans F(est(R))) zipF F(al)
        ⊑ := transLax(est(R))
      NE(𝟙, moves trans F(P(est(R))) F(est(R))) zipF F(al)
        = := Fcomp(P(est(R)), est(R))
      NE(𝟙, moves trans F(P(est(R)) est(R))) zipF F(al)
        ⊑ := pEst(R)
      NE(𝟙, moves trans F(union est(R))) zipF F(al)
        = := Fcomp(union, est(R))
      NE(𝟙, moves trans F(union) F(est(R))) zipF F(al)
        = := neComp(moves trans F(union), F(est(R)))
      NE(𝟙, moves trans F(union)) NE(𝟙, F(est(R))) zipF F(al)
        ⊑ := zipFLax(est(R))
      NE(𝟙, moves trans F(union)) zipF F(NE(𝟙, est(R))) F(al)
        = := Fcomp(NE(𝟙, est(R)), al)
      NE(𝟙, moves trans F(union)) zipF F(NE(𝟙, est(R)) al)
        ⊑ := alpha713
      NE(𝟙, moves trans F(union)) zipF F(cp E(al) est(R))
        = := Fcomp(cp E(al), est(R))
      NE(𝟙, moves trans F(union)) zipF F(cp E(al)) F(est(R))
        = := ≜ gen
      gen F(est(R))

    -- lax fold fusion with the step `h` whole (`⦇h⦈ = fold1(inl h, inr h)`), so its premise is `fusion`
    theorem neLaxF(h : NE([N],β) ⟶ β, k : NE([N],γ) ⟶ γ, T : γ ⟶ β) if NE(𝟙, T) h ⊑ k T then fold1(inl h, inr h) ⊑ fold1(inl k, inr k) T by Rel.Lang.Tm.neLaxFold_den
    theorem setifyLax(S : α ⟶ β) : F(S) setify ⊑ setify P(S) by Rel.Lang.Tm.setifyLaxP_den

    theorem qfoldLe if NE(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold ⊑ genFold F(est(R)) := calc
      qFold
        := ≜ qFold
      fold1(inl Q, inr Q)
        ⊑ := neLaxF(Q, gen, F(est(R)))
      fold1(inl gen, inr gen) F(est(R))
        := ≜ genFold
      genFold F(est(R))

    theorem cylLaws if NE(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold setify est(R) ⊑ paths est(R) := calc
      qFold setify est(R)
        ⊑ := qfoldLe
      genFold F(est(R)) setify est(R)
        ⊑ := setifyLax(est(R))
      genFold setify P(est(R)) est(R)
        ⊑ := pEst(R)
      genFold setify union est(R)
        = := ≜ paths
      paths est(R)

end Rel.Programs
