import Rel.Programs.Prelude
import Rel.Programs.ListFix
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.EstPoly
import Rel.Lang.Laws.AopA6_TreeTip

/-! # Shortest paths on a cylinder, the list version

B&dM §7.4 pp.179-183 (freyd `diag/allegory-appendix.typ:120-464`): the book's own functors, each an object with its
relator of the same name (architecture §7). `N(A) = [A]` the array (its length is `n`), its relator the list map `F`;
`L(A) = μ(NE(A))` with `NE(A, X) = A + (A×X)` the non-empty list `list⁺`; `P(A) = [A]` a set (ascending, distinct), its
relator the Egli-Milner `P(S)`, since `P` is no PF. A column is `N(ℕ)`, a path `L(ℕ)`, the candidate paths into a row a
set `P(L(ℕ))`; `up` and `down` are `listFix`'s. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.listFix in
rel_program cylinderList where
    obj ℕ = 0…40                                                       -- the squares and their sums, non-negative
    obj NE(A, X) = A + (A×X)                                           -- F(A,X) = A + A×X, p.179
    obj N(A) = [A]                                                     -- a sequence, the array
    N(S : A ⟶ B) : N(A) ⟶ N(B) ≜ list(S)                                  -- its relator, the list map
    obj L(A) = μ(NE(A))                                                -- the non-empty list, p.179
    obj P(A) = [A]                                                     -- a set: ascending, distinct (`setify`)
    P(S : A ⟶ B) : P(A) ⟶ P(B) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°   -- Egli-Milner: each member of the target has an S-preimage in the source, each of the source an S-image in the target

    moves : N(A) ⟶ P(N(A)) ≜ Λ(up ∪ 𝟙 ∪ down)                          -- NA ⟶ PNA, p.180: the set {up x, x, down x}
    union : P(P(A)) ⟶ P(A) ≜ Λ(∋ ∋)                                    -- PPX ⟶ PX
    trans : P(N(A)) ⟶ N(P(A)) ≜ ⦇nil, e ∪ ((𝟙 − dom(e)) zip list(snoc setify))⦈ where e ≜ (nil°×𝟙) π₂ list(τ)   -- PNA ⟶ NPA, p.180: component k = the set of k-th components; the first row starts the columns
    zipF : NE(N(A),N(B)) ⟶ N(NE(A,B)) ≜ [list(inl), zip list(inr)]          -- F(NA,NB) ⟶ N F(A,B), p.181, `zip = 𝟙 + zip'`
    cp : NE(A,P(B)) ⟶ P(NE(A,B)) ≜ Λ(NE(𝟙,∋))                          -- Λ(F(𝟙,∋)), p.126, 181
    al : NE(A,L(A)) ⟶ L(A) ≜ α(NE(A,L(A)), L(A))                       -- α = [τ, cons], p.179
    gen : NE(N(A),N(P(L(A)))) ⟶ N(P(L(A))) ≜ NE(𝟙, moves trans list(union)) zipF list(cp E(al))   -- p.181, (7.10)
    genFold : L(N(A)) ⟶ N(P(L(A))) ≜ ⦇gen⦈                              -- L(NA) ⟶ N(P(LA)), p.182
    paths : L(N(A)) ⟶ P(L(A)) ≜ genFold setify union                   -- p.182
    cost : L(ℕ) ⟶ ℕ ≜ ⦇𝟙, plus⦈
    R : L(ℕ) ⟶ L(ℕ) ≜ cost ≤ cost°                                     -- p.179: a path is R-below another when it costs no more
    Q : NE(N(ℕ),P(L(ℕ))) ⟶ P(L(ℕ)) ≜ NE(𝟙, moves trans list(est(R))) zipF list(al)   -- p.183
    qFold : L(N(ℕ)) ⟶ P(L(ℕ)) ≜ ⦇Q⦈

    /- The run of the book on the columns `1 2 3 4` and `5 6 7 8` (m = 2, n = 4, p = 3). -/

    obj K = {a}
    x : K ⟶ [[ℕ]] ≜ {(a,[1 2 3 4] [5 6 7 8])}
    y : K ⟶ [[ℕ]] ≜ {(a,[[5 6 7 8]])}
    row : K ⟶ [ℕ] ≜ {(a,5 6 7 8)}
    test row moves trans = {(a,[5 6 8] [5 6 7] [6 7 8] [5 7 8])}
    test y qFold = {(a,[5] [6] [7] [8])}
    test x genFold = {(a,[[1 5] [1 6] [1 8]] [[2 5] [2 6] [2 7]] [[3 6] [3 7] [3 8]] [[4 5] [4 7] [4 8]])}
    test x paths = {(a,[1 5] [1 6] [1 8] [2 5] [2 6] [2 7] [3 6] [3 7] [3 8] [4 5] [4 7] [4 8])}
    test x qFold = {(a,[1 5] [2 5] [3 6] [4 5])}
    test x qFold setify est(R) = {(a,1 5)}
    test x qFold setify est(R) cost = {(a,6)}
    test x paths est(R) = {(a,1 5)}
    test x qFold setify est(R) ⊑ x paths est(R)
    c : K ⟶ N(P(L(ℕ))) ≜ y genFold
    w : K ⟶ NE(N(ℕ),N(P(L(ℕ)))) ≜ ⟨x at(0), c⟩ inr
    test w NE(𝟙, list(est(R))) Q ⊑ w gen list(est(R))

    /- The laws `fusion` cites (p.182-183), each by its lemma. `lamLax`: `Λ(φ)` is lax natural from `G` to `P(S)`
       (`setify` at `φ = ∋`, `moves` at `φ = up ∪ 𝟙 ∪ down`); `pEst`: the cheapest of the rows' cheapest; `alpha713`:
       (7.13) at both summands of `α`; `neLax`: lax fusion of `⦇w, S⦈` on `L(A)`; `neComp`: `NE(𝟙,−)` is a functor,
       as the curried `C(X) = N(ℕ) + (N(ℕ)×X)`, where `gmapComp` puts one relation at every position. `transLax`,
       `transSet` hold after `moves`, whose sets are non-empty with rows of one length: there `trans` is the columns,
       which read the set's members only (`transSet`, its arrangement as an array drops out). -/

    obj C(X) = N(ℕ) + (N(ℕ)×X)
    theorem lamLax(G : D ⟶ A, φ : A ⟶ B, ψ : D ⟶ E, S : E ⟶ B) if dom(Λ(ψ)) = 𝟙, G φ ⊑ ψ S, G° ψ ⊑ φ S° then G Λ(φ) ⊑ Λ(ψ) P(S) by Rel.Lang.Tm.lamLax_den
    theorem movesLax(S : A ⟶ B) : list(S) moves ⊑ moves P(list(S)) by Rel.Lang.Tm.movesLaxP_den
    theorem pEst(S : A ⟶ A) if S S ⊑ S then P(est(S)) est(S) ⊑ union est(S) by Rel.Lang.Tm.pEst_den
    theorem transLax(S : A ⟶ B) : moves P(list(S)) trans ⊑ moves trans list(P(S)) by Rel.Lang.Tm.transLax_den
    theorem transSet : moves P(𝟙) trans = moves trans by Rel.Lang.Tm.transSet_den
    theorem zipFLax(S : B ⟶ D) : NE(𝟙,list(S)) zipF ⊑ zipF list(NE(𝟙,S)) by Rel.Lang.Tm.zipFLax_den
    theorem alpha713 if NE(𝟙,R) ⊑ al R al° then NE(𝟙,est(R)) al ⊑ cp E(al) est(R) by Rel.Lang.Tm.alpha713_den
    theorem neLax(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ D, S' : A×D ⟶ D, T : D ⟶ B) if NE(𝟙, T) [w, S] ⊑ [w', S'] T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.neLax_den
    theorem neComp(A : D ⟶ E, B : E ⟶ F) : C(A) C(B) = C(A B) by Rel.Lang.Tm.gmapComp_den(C)

    /- The relator laws (AOP §5.1) of `N` and `P`, which make each a relator (architecture §7). `P(𝟙)` is `𝟙` only on
       canonical values, `∋` being extensional only there: its identity is stated through `setify`. -/
    theorem nComp(R : A ⟶ B, S : B ⟶ D) : N(R S) = N(R) N(S) by Rel.Lang.Tm.nComp_den
    theorem nMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then N(R) ⊑ N(S) by Rel.Lang.Tm.nMono_den
    theorem nConv(R : A ⟶ B) : N(R°) = N(R)° by Rel.Lang.Tm.nConv_den
    theorem nId : N(𝟙) = 𝟙 by Rel.Lang.Tm.nId_den
    theorem pComp(R : A ⟶ B, S : B ⟶ D) : P(R S) = P(R) P(S) by Rel.Lang.Tm.pComp_den
    theorem pMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then P(R) ⊑ P(S) by Rel.Lang.Tm.pMono_den
    theorem pConv(R : A ⟶ B) : P(R°) = P(R)° by Rel.Lang.Tm.pConv_den
    theorem pCanon : ran(setify) P(𝟙) ran(setify) = ran(setify) by Rel.Lang.Tm.pCanon_den   -- (i) P(𝟙) is = on canonical values
    theorem pEntire : 𝟙 ⊑ setify setify° by Rel.Lang.Tm.pEntire_den                         -- (ii) setify is entire
    theorem pClass : setify ⊑ P(𝟙) by Rel.Lang.Tm.pClass_den                                 -- (iii) each value is P(𝟙) its image

    -- `fusion` (p.183), `T = F(est(R))`, opened at `Q` by its definition
    theorem fusion if NE(𝟙,R) ⊑ al R al°, R R ⊑ R then NE(𝟙, list(est(R))) Q ⊑ gen list(est(R)) := calc
      NE(𝟙, list(est(R))) Q
        := ≜ Q
      NE(𝟙, list(est(R))) NE(𝟙, moves trans list(est(R))) zipF list(al)
        = := neComp(list(est(R)), moves trans list(est(R)))
      NE(𝟙, list(est(R)) moves trans list(est(R))) zipF list(al)
        ⊑ := movesLax(est(R))
      NE(𝟙, moves P(list(est(R))) trans list(est(R))) zipF list(al)
        ⊑ := transLax(est(R))
      NE(𝟙, moves trans list(P(est(R))) list(est(R))) zipF list(al)
        = := Fcomp(P(est(R)), est(R))
      NE(𝟙, moves trans list(P(est(R)) est(R))) zipF list(al)
        ⊑ := pEst(R)
      NE(𝟙, moves trans list(union est(R))) zipF list(al)
        = := Fcomp(union, est(R))
      NE(𝟙, moves trans list(union) list(est(R))) zipF list(al)
        = := neComp(moves trans list(union), list(est(R)))
      NE(𝟙, moves trans list(union)) NE(𝟙, list(est(R))) zipF list(al)
        ⊑ := zipFLax(est(R))
      NE(𝟙, moves trans list(union)) zipF list(NE(𝟙, est(R))) list(al)
        = := Fcomp(NE(𝟙, est(R)), al)
      NE(𝟙, moves trans list(union)) zipF list(NE(𝟙, est(R)) al)
        ⊑ := alpha713
      NE(𝟙, moves trans list(union)) zipF list(cp E(al) est(R))
        = := Fcomp(cp E(al), est(R))
      NE(𝟙, moves trans list(union)) zipF list(cp E(al)) list(est(R))
        = := ≜ gen
      gen list(est(R))

    -- lax fold fusion with the step `h` whole (`⦇h⦈ = fold1(inl h, inr h)`), so its premise is `fusion`
    theorem neLaxF(h : NE(N(ℕ),B) ⟶ B, k : NE(N(ℕ),D) ⟶ D, T : D ⟶ B) if NE(𝟙, T) h ⊑ k T then fold1(inl h, inr h) ⊑ fold1(inl k, inr k) T by Rel.Lang.Tm.neLaxFold_den
    theorem setifyLax(S : A ⟶ B) : list(S) setify ⊑ setify P(S) by Rel.Lang.Tm.setifyLaxP_den

    theorem qfoldLe if NE(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold ⊑ genFold list(est(R)) := calc
      qFold
        := ≜ qFold
      fold1(inl Q, inr Q)
        ⊑ := neLaxF(Q, gen, list(est(R)))
      fold1(inl gen, inr gen) list(est(R))
        := ≜ genFold
      genFold list(est(R))

    theorem cylLaws if NE(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold setify est(R) ⊑ paths est(R) := calc
      qFold setify est(R)
        ⊑ := qfoldLe
      genFold list(est(R)) setify est(R)
        ⊑ := setifyLax(est(R))
      genFold setify P(est(R)) est(R)
        ⊑ := pEst(R)
      genFold setify union est(R)
        = := ≜ paths
      paths est(R)

end Rel.Programs
