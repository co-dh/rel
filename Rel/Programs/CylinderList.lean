import Rel.Programs.Prelude
import Rel.Programs.ListFix
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.EstPoly
import Rel.Lang.Laws.AopA6_TreeTip
import Rel.Lang.Laws.AopA5_3
import Rel.Lang.Laws.AopA5_6_ListCombinators
import Rel.Programs.Aop.A5_7
import Rel.Lang.Laws.AopS2_30
import Rel.Lang.Laws.AopA10_3_Tardy

/-! # Shortest paths on a cylinder, the list version

B&dM §7.4 pp.179-183 (freyd `diag/allegory-appendix.typ:120-464`): the book's own functors, each an object with its
relator of the same name (architecture §7). `N(A) = [A]` the array (its length is `n`), its relator the list map `L`;
`μ(L⁺(A))` with `L⁺(A, X) = A + (A×X)` the non-empty list `list⁺`; `P(A) = [A]` a set (ascending, distinct), its
relator the Egli-Milner `P(S)`, since `P` is no PF. A column is `N(ℕ)`, a path `μ(L⁺(ℕ))`, the candidate paths into a row a
set `P(μ(L⁺(ℕ)))`; `up` and `down` are `listFix`'s. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.listFix Rel.Programs.aopA5_7 in
rel_program cylinderList where
    obj ℕ = 0…40                                                       -- the squares and their sums, non-negative
    obj L⁺(A, X) = A + (A×X)                                           -- F(A,X) = A + A×X, p.179
    obj N(A) = [A]                                                     -- a sequence, the array
    N(S : A ⟶ B) : N A ⟶ N B ≜ L(S)                              -- its relator, the list map
    obj P(A) = [A]                                                     -- a set: ascending, distinct (`setify`)
    P(S : A ⟶ B) : P A ⟶ P B ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°   -- Egli-Milner: each member of the target has an S-preimage in the source, each of the source an S-image in the target

    moves : N A ⟶ P N A ≜ Λ(up ∪ 𝟙 ∪ down)                          -- NA ⟶ PNA, p.180: the set {up x, x, down x}
    union : P P A ⟶ P A ≜ Λ(∋ ∋)                                    -- PPX ⟶ PX
    trans : P N A ⟶ N P A ≜ ⦇nil, e ∪ ((𝟙 − dom(e)) zip N(snoc setify))⦈ where e ≜ (nil°×𝟙) π₂ N(τ)   -- PNA ⟶ NPA, p.180: component k = the set of k-th components; the first row starts the columns
    zipF : L⁺(N A, N B) ⟶ N L⁺(A,B) ≜ [N(inl), zip N(inr)]          -- F(NA,NB) ⟶ N F(A,B), p.181, `zip = 𝟙 + zip'`
    cp : L⁺(A, P B) ⟶ P L⁺(A,B) ≜ Λ(L⁺(𝟙,∋))                          -- Λ(F(𝟙,∋)), p.126, 181
    al : L⁺(A,μ(L⁺(A))) ⟶ μ(L⁺(A)) ≜ α(L⁺(A,μ(L⁺(A))), μ(L⁺(A)))                       -- α = [τ, cons], p.179
    gen : L⁺(N A, N P μ(L⁺(A))) ⟶ N P μ(L⁺(A)) ≜ L⁺(𝟙, moves trans N(union)) zipF N(cp E(al))   -- p.181, (7.10)
    genFold : μ(L⁺(N A)) ⟶ N P μ(L⁺(A)) ≜ ⦇gen⦈                              -- N(NA) ⟶ N(P(LA)), p.182
    paths : μ(L⁺(N A)) ⟶ P μ(L⁺(A)) ≜ genFold setify union                   -- p.182
    cost : μ(L⁺(ℕ)) ⟶ ℕ ≜ ⦇𝟙, plus⦈
    R : μ(L⁺(ℕ)) ⟶ μ(L⁺(ℕ)) ≜ cost ≤ cost°                                     -- p.179: a path is R-below another when it costs no more
    Q : L⁺(N ℕ, P μ(L⁺(ℕ))) ⟶ P μ(L⁺(ℕ)) ≜ L⁺(𝟙, moves trans N(est(R))) zipF N(al)   -- p.183
    qFold : μ(L⁺(N ℕ)) ⟶ P μ(L⁺(ℕ)) ≜ ⦇Q⦈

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
    c : K ⟶ N P μ(L⁺(ℕ)) ≜ y genFold
    w : K ⟶ L⁺(N ℕ, N P μ(L⁺(ℕ))) ≜ ⟨x at(0), c⟩ inr
    test w L⁺(𝟙, N(est(R))) Q ⊑ w gen N(est(R))

    /- The laws `fusion` cites (p.182-183), each by its lemma. `lamLax`: `Λ(φ)` is lax natural from `G` to `P(S)`
       (`setify` at `φ = ∋`, `moves` at `φ = up ∪ 𝟙 ∪ down`); `pEst`: the cheapest of the rows' cheapest; `alpha713`:
       (7.13) at both summands of `α`; `neLax`: lax fusion of `⦇w, S⦈` on `μ(L⁺(A))`; `neComp`: `L⁺(𝟙,−)` is a functor,
       as the curried `C(X) = N(ℕ) + (N(ℕ)×X)`, where `gmapComp` puts one relation at every position. `transLax`,
       `transSet` hold after `moves`, whose sets are non-empty with rows of one length: there `trans` is the columns,
       which read the set's members only (`transSet`, its arrangement as an array drops out). -/

    obj C(X) = N(ℕ) + (N(ℕ)×X)
    theorem lamLax(G : D ⟶ A, φ : A ⟶ B, ψ : D ⟶ E, S : E ⟶ B) if dom(Λ(ψ)) = 𝟙, G φ ⊑ ψ S, G° ψ ⊑ φ S° then G Λ(φ) ⊑ Λ(ψ) P(S) by Rel.Lang.Tm.lamLax_den
    theorem pEst(S : A ⟶ A) if S S ⊑ S then P(est(S)) est(S) ⊑ union est(S) by Rel.Lang.Tm.pEst_den
    theorem transLax(S : A ⟶ B) : moves P(N(S)) trans ⊑ moves trans N(P(S)) by Rel.Lang.Tm.transLax_den
    theorem transSet : moves P(𝟙) trans = moves trans by Rel.Lang.Tm.transSet_den
    theorem alpha713 if L⁺(𝟙,R) ⊑ al R al° then L⁺(𝟙,est(R)) al ⊑ cp E(al) est(R) by Rel.Lang.Tm.alpha713_den
    theorem neLax(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ D, S' : A×D ⟶ D, T : D ⟶ B) if L⁺(𝟙, T) [w, S] ⊑ [w', S'] T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.neLax_den
    theorem neComp(A : D ⟶ E, B : E ⟶ F) : C(A) C(B) = C(A B) by Rel.Lang.Tm.gmapComp_den(C)

    /- The relator laws (AOP §5.1) of `N` and `P`, which make each a relator (architecture §7). `P(𝟙)` is `𝟙` only on
       canonical values, `∋` being extensional only there: its identity is stated through `setify`. -/
    theorem nComp(R : A ⟶ B, S : B ⟶ D) : N(R S) = N(R) N(S) := calc
      N(R S)
        = := Fcomp(R, S)
      N(R) N(S)
    theorem nMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then N(R) ⊑ N(S) by Rel.Lang.Tm.nMono_den
    theorem nConv(R : A ⟶ B) : N(R°) = N(R)° by Rel.Lang.Tm.nConv_den
    theorem nId : N(𝟙) = 𝟙 by Rel.Lang.Tm.nId_den
    theorem pComp(R : A ⟶ B, S : B ⟶ D) : P(R S) = P(R) P(S) by Rel.Lang.Tm.pComp_den
    theorem pMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then P(R) ⊑ P(S) by Rel.Lang.Tm.pMono_den
    theorem pConv(R : A ⟶ B) : P(R°) = P(R)° by Rel.Lang.Tm.pConv_den
    theorem pCanon : ran(setify) P(𝟙) ran(setify) = ran(setify) by Rel.Lang.Tm.pCanon_den   -- (i) P(𝟙) is = on canonical values
    theorem pEntire : 𝟙 ⊑ setify setify° by Rel.Lang.Tm.pEntire_den                         -- (ii) setify is entire
    theorem pClass : setify ⊑ P(𝟙) by Rel.Lang.Tm.pClass_den                                 -- (iii) each value is P(𝟙) its image

    -- `movesLax` by `lamLax` at `G = N(S)`, `φ = ψ = up ∪ 𝟙 ∪ down`: its premises from `listFix`'s `upLax`, `downLax`
    theorem movesTotal : dom(Λ(up ∪ 𝟙 ∪ down)) = 𝟙 by Rel.Lang.Tm.movesTotal_den
    theorem idComm(R : A ⟶ B) : R 𝟙 = 𝟙 R by Rel.Lang.Tm.idComm_den
    theorem upN(S : A ⟶ B) : N(S) up ⊑ up N(S) := calc
      N(S) up
        ⊑ := upLax(S)
      up N(S)
    theorem downN(S : A ⟶ B) : N(S) down ⊑ down N(S) := calc
      N(S) down
        ⊑ := downLax(S)
      down N(S)
    theorem idN(S : A ⟶ B) : N(S) 𝟙 ⊑ 𝟙 N(S) := calc
      N(S) 𝟙
        = := idComm(N(S))
      𝟙 N(S)
    theorem upIdN(S : A ⟶ B) : N(S) (up ∪ 𝟙) ⊑ (up ∪ 𝟙) N(S) := calc
      N(S) (up ∪ 𝟙)
        ⊑ := unionSlides(N(S), N(S), up, 𝟙, up, 𝟙)
      (up ∪ 𝟙) N(S)
    theorem movesPre(S : A ⟶ B) : N(S) (up ∪ 𝟙 ∪ down) ⊑ (up ∪ 𝟙 ∪ down) N(S) := calc
      N(S) (up ∪ 𝟙 ∪ down)
        ⊑ := unionSlides(N(S), N(S), up ∪ 𝟙, down, up ∪ 𝟙, down)
      (up ∪ 𝟙 ∪ down) N(S)
    theorem movesPreC(S : A ⟶ B) : N(S)° (up ∪ 𝟙 ∪ down) ⊑ (up ∪ 𝟙 ∪ down) N(S)° := calc
      N(S)° (up ∪ 𝟙 ∪ down)
        = := nConv(S)
      N(S°) (up ∪ 𝟙 ∪ down)
        ⊑ := movesPre(S°)
      (up ∪ 𝟙 ∪ down) N(S°)
        = := nConv(S)
      (up ∪ 𝟙 ∪ down) N(S)°
    theorem movesLax(S : A ⟶ B) : N(S) moves ⊑ moves P(N(S)) := calc
      N(S) moves
        := ≜ moves
      N(S) Λ(up ∪ 𝟙 ∪ down)
        ⊑ := lamLax(N(S), up ∪ 𝟙 ∪ down, up ∪ 𝟙 ∪ down, N(S))
      Λ(up ∪ 𝟙 ∪ down) P(N(S))
        := ≜ moves
      moves P(N(S))

    -- `zipF` is lax natural in both places: `zip` is, and `L⁺(R,S)` is `inl`, `inr` composed after `R`, `R×S`
    theorem sumMapJunc(R : A ⟶ B, S : D ⟶ E, T : B ⟶ G, U : E ⟶ G) : [R inl, S inr] [T, U] = [R T, S U] by Rel.Lang.Tm.sumMapJunc_den
    theorem juncComp(R : A ⟶ G, S : B ⟶ G, T : G ⟶ H) : [R, S] T = [R T, S T] by Rel.Lang.Tm.junc_comp_den
    theorem inlJunc(Z : A ⟶ G, U : B ⟶ G) : inl [Z, U] = Z by Rel.Lang.Tm.gInl_den
    theorem inrJunc(Z : A ⟶ G, U : B ⟶ G) : inr [Z, U] = U by Rel.Lang.Tm.gInr_den
    theorem zipFLax2(R : A ⟶ B, S : D ⟶ E) : L⁺(N(R),N(S)) zipF ⊑ zipF N(L⁺(R,S)) := calc
      L⁺(N(R),N(S)) zipF
        := ≜ zipF
      [N(R) inl, (N(R)×N(S)) inr] [N(inl), zip N(inr)]
        = := sumMapJunc(N(R), N(R)×N(S), N(inl), zip N(inr))
      [N(R) N(inl), (N(R)×N(S)) zip N(inr)]
        ⊑ := zipLax2(R, S)
      [N(R) N(inl), zip N(R×S) N(inr)]
        = := Fcomp(R, inl)
      [N(R inl), zip N(R×S) N(inr)]
        = := Fcomp(R×S, inr)
      [N(R inl), zip N((R×S) inr)]
        = := inlJunc(R inl, (R×S) inr)
      [N(inl [R inl, (R×S) inr]), zip N((R×S) inr)]
        = := inrJunc(R inl, (R×S) inr)
      [N(inl [R inl, (R×S) inr]), zip N(inr [R inl, (R×S) inr])]
        = := Fcomp(inl, [R inl, (R×S) inr])
      [N(inl) N([R inl, (R×S) inr]), zip N(inr [R inl, (R×S) inr])]
        = := Fcomp(inr, [R inl, (R×S) inr])
      [N(inl) N([R inl, (R×S) inr]), zip N(inr) N([R inl, (R×S) inr])]
        = := juncComp(N(inl), zip N(inr), N([R inl, (R×S) inr]))
      [N(inl), zip N(inr)] N([R inl, (R×S) inr])
        := ≜ zipF
      zipF N(L⁺(R,S))
    theorem zipFLax(S : B ⟶ D) : L⁺(𝟙,N(S)) zipF ⊑ zipF N(L⁺(𝟙,S)) := calc
      L⁺(𝟙,N(S)) zipF
        = := nId
      L⁺(N(𝟙),N(S)) zipF
        ⊑ := zipFLax2(𝟙, S)
      zipF N(L⁺(𝟙,S))

    -- `fusion` (p.183), `T = F(est(R))`, opened at `Q` by its definition
    theorem fusion if L⁺(𝟙,R) ⊑ al R al°, R R ⊑ R then L⁺(𝟙, N(est(R))) Q ⊑ gen N(est(R)) := calc
      L⁺(𝟙, N(est(R))) Q
        := ≜ Q
      L⁺(𝟙, N(est(R))) L⁺(𝟙, moves trans N(est(R))) zipF N(al)
        = := neComp(N(est(R)), moves trans N(est(R)))
      L⁺(𝟙, N(est(R)) moves trans N(est(R))) zipF N(al)
        ⊑ := movesLax(est(R))
      L⁺(𝟙, moves P(N(est(R))) trans N(est(R))) zipF N(al)
        ⊑ := transLax(est(R))
      L⁺(𝟙, moves trans N(P(est(R))) N(est(R))) zipF N(al)
        = := Fcomp(P(est(R)), est(R))
      L⁺(𝟙, moves trans N(P(est(R)) est(R))) zipF N(al)
        ⊑ := pEst(R)
      L⁺(𝟙, moves trans N(union est(R))) zipF N(al)
        = := Fcomp(union, est(R))
      L⁺(𝟙, moves trans N(union) N(est(R))) zipF N(al)
        = := neComp(moves trans N(union), N(est(R)))
      L⁺(𝟙, moves trans N(union)) L⁺(𝟙, N(est(R))) zipF N(al)
        ⊑ := zipFLax(est(R))
      L⁺(𝟙, moves trans N(union)) zipF N(L⁺(𝟙, est(R))) N(al)
        = := Fcomp(L⁺(𝟙, est(R)), al)
      L⁺(𝟙, moves trans N(union)) zipF N(L⁺(𝟙, est(R)) al)
        ⊑ := alpha713
      L⁺(𝟙, moves trans N(union)) zipF N(cp E(al) est(R))
        = := Fcomp(cp E(al), est(R))
      L⁺(𝟙, moves trans N(union)) zipF N(cp E(al)) N(est(R))
        = := ≜ gen
      gen N(est(R))

    -- lax fold fusion with the step `h` whole (`⦇h⦈ = fold1(inl h, inr h)`), so its premise is `fusion`
    theorem neLaxF(h : L⁺(N(ℕ),B) ⟶ B, k : L⁺(N(ℕ),D) ⟶ D, T : D ⟶ B) if L⁺(𝟙, T) h ⊑ k T then fold1(inl h, inr h) ⊑ fold1(inl k, inr k) T by Rel.Lang.Tm.neLaxFold_den
    theorem setifyLax(S : A ⟶ B) : N(S) setify ⊑ setify P(S) by Rel.Lang.Tm.setifyLaxP_den

    /- `gen` is lax natural for every `R` (p.180: `NPLR · generate ⊇ generate · F(NR, NPLR)`), from its components'
       lax laws: `L⁺` a functor in both places (`lpCompR`, `lpCompL` state `𝟙`: a bare `𝟙` argument leaves its object
       open), `zipF`, `union`, `cp` and `E(α)` lax natural, `α` natural (`alNat`). -/
    theorem lpComp(R : A ⟶ B, S : D ⟶ E, T : B ⟶ G, U : E ⟶ H) : L⁺(R,S) L⁺(T,U) = L⁺(R T, S U) by Rel.Lang.Tm.lpComp_den
    theorem lpConv(R : A ⟶ B, S : D ⟶ E) : L⁺(R,S)° = L⁺(R°,S°) by Rel.Lang.Tm.lpConv_den
    theorem lpCompR(R : A ⟶ B, S : D ⟶ E, U : E ⟶ H) : L⁺(R,S) L⁺(𝟙,U) = L⁺(R, S U) := calc
      L⁺(R,S) L⁺(𝟙,U)
        = := lpComp(R, S, 𝟙, U)
      L⁺(R 𝟙, S U)
        = := idComm(R)
      L⁺(R, S U)
    theorem lpCompL(R : A ⟶ B, S : D ⟶ E, U : G ⟶ D) : L⁺(𝟙,U) L⁺(R,S) = L⁺(R, U S) := calc
      L⁺(𝟙,U) L⁺(R,S)
        = := lpComp(𝟙, U, R, S)
      L⁺(R, U S)
    theorem meetLe(R : A ⟶ B, S : A ⟶ B) : R ∩ S ⊑ R by Rel.Lang.Tm.meetLe_den
    theorem divCompLe(R : A ⟶ G, S : B ⟶ G) : (R / S) S ⊑ R by Rel.Lang.Tm.div_comp_le_den
    theorem unionTotal : dom(Λ(∋ ∋)) = 𝟙 by Rel.Lang.Tm.unionTotal_den

    -- each member of a `P(S)`-image is an `S`-image of a member: the first half of Egli-Milner
    theorem pMem(S : A ⟶ B) : P(S) ∋ ⊑ ∋ S := calc
      P(S) ∋
        := ≜ P
      ((∋ S)/∋ ∩ ((∋ S°)/∋)°) ∋
        ⊑ := meetLe((∋ S)/∋, ((∋ S°)/∋)°)
      ((∋ S)/∋) ∋
        ⊑ := divCompLe(∋ S, ∋)
      ∋ S

    -- `unionLax` by `lamLax` at `G = P(P(S))`, `φ = ψ = ∋ ∋`: its premises from `pMem`, `pConv`
    theorem unionPre(S : A ⟶ B) : P(P(S)) (∋ ∋) ⊑ (∋ ∋) S := calc
      P(P(S)) (∋ ∋)
        ⊑ := pMem(P(S))
      ∋ P(S) ∋
        ⊑ := pMem(S)
      (∋ ∋) S
    theorem unionPreC(S : A ⟶ B) : P(P(S))° (∋ ∋) ⊑ (∋ ∋) S° := calc
      P(P(S))° (∋ ∋)
        = := pConv(P(S))
      P(P(S)°) ∋ ∋
        ⊑ := pMem(P(S)°)
      ∋ P(S)° ∋
        = := pConv(S)
      ∋ P(S°) ∋
        ⊑ := pMem(S°)
      (∋ ∋) S°
    theorem unionLax(S : A ⟶ B) : P(P(S)) union ⊑ union P(S) := calc
      P(P(S)) union
        := ≜ union
      P(P(S)) Λ(∋ ∋)
        ⊑ := lamLax(P(P(S)), ∋ ∋, ∋ ∋, S)
      Λ(∋ ∋) P(S)
        := ≜ union
      union P(S)
    -- `cpLax` by `lamLax` at `G = L⁺(R,P(S))`, `φ = ψ = L⁺(𝟙,∋)`: its premises from `pMem` inside `L⁺`
    theorem cpTotal : dom(Λ(L⁺(𝟙,∋))) = 𝟙 by Rel.Lang.Tm.cpTotal_den
    theorem cpPre(R : A ⟶ B, S : D ⟶ E) : L⁺(R,P(S)) L⁺(𝟙,∋) ⊑ L⁺(𝟙,∋) L⁺(R,S) := calc
      L⁺(R,P(S)) L⁺(𝟙,∋)
        = := lpCompR(R, P(S), ∋)
      L⁺(R, P(S) ∋)
        ⊑ := pMem(S)
      L⁺(R, ∋ S)
        = := lpCompL(R, S, ∋)
      L⁺(𝟙,∋) L⁺(R,S)
    theorem cpPreC(R : A ⟶ B, S : D ⟶ E) : L⁺(R,P(S))° L⁺(𝟙,∋) ⊑ L⁺(𝟙,∋) L⁺(R,S)° := calc
      L⁺(R,P(S))° L⁺(𝟙,∋)
        = := lpConv(R, P(S))
      L⁺(R°,P(S)°) L⁺(𝟙,∋)
        = := pConv(S)
      L⁺(R°,P(S°)) L⁺(𝟙,∋)
        = := lpCompR(R°, P(S°), ∋)
      L⁺(R°, P(S°) ∋)
        ⊑ := pMem(S°)
      L⁺(R°, ∋ S°)
        = := lpCompL(R°, S°, ∋)
      L⁺(𝟙,∋) L⁺(R°,S°)
        = := lpConv(R, S)
      L⁺(𝟙,∋) L⁺(R,S)°
    theorem cpLax(R : A ⟶ B, S : D ⟶ E) : L⁺(R,P(S)) cp ⊑ cp P(L⁺(R,S)) := calc
      L⁺(R,P(S)) cp
        := ≜ cp
      L⁺(R,P(S)) Λ(L⁺(𝟙,∋))
        ⊑ := lamLax(L⁺(R,P(S)), L⁺(𝟙,∋), L⁺(𝟙,∋), L⁺(R,S))
      Λ(L⁺(𝟙,∋)) P(L⁺(R,S))
        := ≜ cp
      cp P(L⁺(R,S))
    theorem consNe(R : A ⟶ B) : (R×L(R)) (𝟙×ne) cons = (𝟙×ne) cons L(R) by Rel.Lang.Tm.consNe_den

    -- `α = [τ, (𝟙×ne) cons]` is natural: `τ` and `cons` are, and `ne` holds of a list exactly when of its image
    theorem alNat(R : A ⟶ B) : L⁺(R, L(R)) al ⊑ al L(R) := calc
      L⁺(R, L(R)) al
        := ≜ al
      [R inl, (R×L(R)) inr] [τ, (𝟙×ne) cons]
        = := sumMapJunc(R, R×L(R), τ, (𝟙×ne) cons)
      [R τ, (R×L(R)) (𝟙×ne) cons]
        = := tauNat(R)
      [τ L(R), (R×L(R)) (𝟙×ne) cons]
        = := consNe(R)
      [τ L(R), (𝟙×ne) cons L(R)]
        = := juncComp(τ, (𝟙×ne) cons, L(R))
      [τ, (𝟙×ne) cons] L(R)
        := ≜ al
      al L(R)

    -- `eAl` by `lamLax` at `G = P(L⁺(R,L(R)))`, `φ = ψ = ∋ α`: its premises from `pMem` and `α` natural both ways
    theorem eTotal : dom(Λ(∋ [τ, (𝟙×ne) cons])) = 𝟙 by Rel.Lang.Tm.eTotal_den
    theorem ePre(R : A ⟶ B) : P(L⁺(R,L(R))) (∋ al) ⊑ (∋ al) L(R) := calc
      P(L⁺(R,L(R))) (∋ al)
        ⊑ := pMem(L⁺(R,L(R)))
      ∋ L⁺(R,L(R)) al
        ⊑ := alNat(R)
      (∋ al) L(R)
    theorem ePreC(R : A ⟶ B) : P(L⁺(R,L(R)))° (∋ al) ⊑ (∋ al) L(R)° := calc
      P(L⁺(R,L(R)))° (∋ al)
        = := pConv(L⁺(R,L(R)))
      P(L⁺(R,L(R))°) ∋ al
        ⊑ := pMem(L⁺(R,L(R))°)
      ∋ L⁺(R,L(R))° al
        = := lpConv(R, L(R))
      ∋ L⁺(R°,L(R)°) al
        = := nConv(R)
      ∋ L⁺(R°,L(R°)) al
        ⊑ := alNat(R°)
      ∋ al L(R°)
        = := nConv(R)
      (∋ al) L(R)°
    theorem eAl(R : A ⟶ B) : P(L⁺(R,L(R))) E(al) ⊑ E(al) P(L(R)) := calc
      P(L⁺(R,L(R))) E(al)
        ⊑ := lamLax(P(L⁺(R,L(R))), ∋ [τ, (𝟙×ne) cons], ∋ [τ, (𝟙×ne) cons], L(R))
      E(al) P(L(R))

    -- the left factor of `gen`'s second place is lax natural for every `S`
    theorem stepLax(S : A ⟶ B) : N(P(S)) moves trans N(union) ⊑ moves trans N(union) N(P(S)) := calc
      N(P(S)) moves trans N(union)
        ⊑ := movesLax(P(S))
      moves P(N(P(S))) trans N(union)
        ⊑ := transLax(P(S))
      moves trans N(P(P(S))) N(union)
        = := Fcomp(P(P(S)), union)
      moves trans N(P(P(S)) union)
        ⊑ := unionLax(S)
      moves trans N(union P(S))
        = := Fcomp(union, P(S))
      moves trans N(union) N(P(S))

    -- its right factor is lax natural; `al` is spelled `[τ, (𝟙×ne) cons]` where it is a cited argument, since alone
    -- `al` leaves its object a `μ`, which does not unify with the array target of `L(R)`
    theorem zipLax(R : A ⟶ B) : L⁺(N(R), N(P(L(R)))) zipF N(cp E(al)) ⊑ zipF N(cp E(al)) N(P(L(R))) := calc
      L⁺(N(R), N(P(L(R)))) zipF N(cp E(al))
        ⊑ := zipFLax2(R, P(L(R)))
      zipF N(L⁺(R, P(L(R)))) N(cp E(al))
        = := Fcomp(L⁺(R, P(L(R))), cp E([τ, (𝟙×ne) cons]))
      zipF N(L⁺(R, P(L(R))) cp E(al))
        ⊑ := cpLax(R, L(R))
      zipF N(cp P(L⁺(R, L(R))) E(al))
        ⊑ := eAl(R)
      zipF N(cp E(al) P(L(R)))
        = := Fcomp(cp E([τ, (𝟙×ne) cons]), P(L(R)))
      zipF N(cp E(al)) N(P(L(R)))

    -- `gen` is lax natural (p.180), each factor by its law and `L⁺` a functor in both places
    theorem genLax(R : A ⟶ B) : L⁺(N(R), N(P(L(R)))) gen ⊑ gen N(P(L(R))) := calc
      L⁺(N(R), N(P(L(R)))) gen
        := ≜ gen
      L⁺(N(R), N(P(L(R)))) L⁺(𝟙, moves trans N(union)) zipF N(cp E(al))
        = := lpCompR(N(R), N(P(L(R))), moves trans N(union))
      L⁺(N(R), N(P(L(R))) moves trans N(union)) zipF N(cp E(al))
        ⊑ := stepLax(L(R))
      L⁺(N(R), moves trans N(union) N(P(L(R)))) zipF N(cp E(al))
        = := lpCompL(N(R), N(P(L(R))), moves trans N(union))
      L⁺(𝟙, moves trans N(union)) L⁺(N(R), N(P(L(R)))) zipF N(cp E(al))
        ⊑ := zipLax(R)
      L⁺(𝟙, moves trans N(union)) zipF N(cp E(al)) N(P(L(R)))
        := ≜ gen
      gen N(P(L(R)))

    theorem qfoldLe if L⁺(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold ⊑ genFold N(est(R)) := calc
      qFold
        := ≜ qFold
      fold1(inl Q, inr Q)
        ⊑ := neLaxF(Q, gen, N(est(R)))
      fold1(inl gen, inr gen) N(est(R))
        := ≜ genFold
      genFold N(est(R))

    theorem cylLaws if L⁺(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold setify est(R) ⊑ paths est(R) := calc
      qFold setify est(R)
        ⊑ := qfoldLe
      genFold N(est(R)) setify est(R)
        ⊑ := setifyLax(est(R))
      genFold setify P(est(R)) est(R)
        ⊑ := pEst(R)
      genFold setify union est(R)
        = := ≜ paths
      paths est(R)

end Rel.Programs
