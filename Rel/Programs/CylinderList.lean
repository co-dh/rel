import Rel.Programs.Prelude
import Rel.Programs.ListFix
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.EstPoly
import Rel.Lang.Laws.AopA6_TreeTip
import Rel.Lang.Laws.AopA5_3
import Rel.Lang.Laws.AopA5_6_ListCombinators
import Rel.Programs.Aop.A5_7
import Rel.Programs.Aop.S2_30
import Rel.Lang.Laws.AopA10_3_Tardy
import Rel.Programs.Aop.S2_10
import Rel.Programs.Aop.A5_2

/-! Shortest paths on a cylinder (B&dM §7.4). A column is `N(ℕ)`, a path `L⁺(ℕ)`,
    and the candidate paths into a row form a set `P(L⁺(ℕ))`. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.listFix Rel.Programs.aopA5_7 Rel.Programs.aopS2_10 Rel.Programs.aopS2_30 Rel.Programs.aopA5_2 in
rel_program cylinderList where
    obj ℕ = 0…40                                                       -- the squares and their sums, non-negative
    -- restated: `open` brings listFix's rows (`al = α`, p.179, and the L⁺ laws) but not its objects
    obj F(A, X) = A + (A×X)                                           -- F(A,X) = A + A×X, p.179
    obj L⁺(A) = μ(F(A))
    L⁺(R : A ⟶ B) : L⁺ A ⟶ L⁺ B ≜ toList L(R) toNonEmpty            -- listFix's relator of `L⁺`
    obj N(A) = [A] -- n-tuple of A
    N(S : A ⟶ B) : N A ⟶ N B ≜ L(S)                              -- its relator, the list map
    moves : N A ⟶ P N A ≜ Λ(up ∪ 𝟙 ∪ down)                          -- NA ⟶ PNA, p.180: the set {up x, x, down x}
    trans : P N A ⟶ N P A ≜ elems ⦇nil, e ∪ ((𝟙 − dom(e)) zip N((elems×𝟙) snoc setify))⦈ where e ≜ (nil°×𝟙) π₂ N(τ)   -- PNA ⟶ NPA, p.180: component k = the set of k-th components; the first row starts the columns
    zipF : F(N A, N B) ⟶ N F(A,B) ≜ [N(inl), zip N(inr)]          -- F(NA,NB) ⟶ N F(A,B), p.181, `zip = 𝟙 + zip'`
    cp : F(A, P B) ⟶ P F(A,B) ≜ Λ(F(𝟙,∋(P(B))))    -- Λ(F(𝟙,∋)), p.126, 181
    -- The power relator takes the algebra's image on candidate sets.
    gen : F(N A, N P L⁺ A) ⟶ N P L⁺ A ≜ F(𝟙, moves trans N(union)) zipF N(cp P(al))   -- p.181, (7.10)
    genFold : L⁺ N A ⟶ N P L⁺ A ≜ ⦇gen⦈                              -- N(NA) ⟶ N(P(LA)), p.182
    paths : L⁺ N A ⟶ P L⁺ A ≜ genFold setify union                   -- p.182
    cost : L⁺ ℕ ⟶ ℕ ≜ ⦇𝟙, plus⦈
    R : L⁺ ℕ ⟶ L⁺ ℕ ≜ cost ≤(ℕ,ℕ) cost°                                   -- p.179: a path is R-below another when it costs no more
    Q : F(N ℕ, N L⁺ ℕ) ⟶ N L⁺ ℕ ≜ F(𝟙, moves trans N(elems est(R))) zipF N(al)   -- p.183
    qFold : L⁺ N ℕ ⟶ N L⁺ ℕ ≜ ⦇Q⦈

    /- The run of the book on the columns `1 2 3 4` and `5 6 7 8` (m = 2, n = 4, p = 3). -/

    obj K = {a}
    x : K ⟶ [[ℕ]] ≜ {(a,[1 2 3 4] [5 6 7 8])}
    y : K ⟶ [[ℕ]] ≜ {(a,[[5 6 7 8]])}
    row : K ⟶ [ℕ] ≜ {(a,5 6 7 8)}
    test row moves trans = {(a,{5,6,8} {5,6,7} {6,7,8} {5,7,8})}
    test y toNonEmpty qFold N(toList) = {(a,[5] [6] [7] [8])}
    -- a set of `L⁺` reads back through `elems`: `P(toList)` is the division `P`, `toList` being no registered map
    test x toNonEmpty genFold N(elems) N(N(toList)) = {(a,[[1 5] [1 6] [1 8]] [[2 5] [2 6] [2 7]] [[3 6] [3 7] [3 8]] [[4 5] [4 7] [4 8]])}
    test x toNonEmpty paths elems N(toList) = {(a,[1 5] [1 6] [1 8] [2 5] [2 6] [2 7] [3 6] [3 7] [3 8] [4 5] [4 7] [4 8])}
    test x toNonEmpty qFold N(toList) = {(a,[1 5] [2 5] [3 6] [4 5])}
    test x toNonEmpty qFold est(R) toList = {(a,1 5)}
    test x toNonEmpty qFold est(R) cost = {(a,6)}
    test x toNonEmpty paths elems est(R) toList = {(a,1 5)}
    test x toNonEmpty qFold est(R) ⊑ x toNonEmpty paths elems est(R)
    c : K ⟶ N P L⁺ ℕ ≜ y toNonEmpty genFold
    w : K ⟶ F(N ℕ, N P L⁺ ℕ) ≜ ⟨x at(0), c⟩ inr
    test w F(𝟙, N(elems est(R))) Q ⊑ w gen N(elems est(R))

    obj C(X) = N(ℕ) + (N(ℕ)×X)
    theorem lamLax(G : D ⟶ A, φ : A ⟶ B, ψ : D ⟶ E, S : E ⟶ B) if dom(Λ(ψ)) = 𝟙, G φ ⊑ ψ S, G° ψ ⊑ φ S° then G Λ(φ) ⊑ Λ(ψ) P(S) by Rel.Lang.Tm.lamSetLax_den
    theorem pEst(S : A ⟶ A) if S S ⊑ S then P(elems est(S)) (elems est(S)) ⊑ union (elems est(S)) by Rel.Lang.Tm.pEst_den
    theorem transLax(S : A ⟶ B) : moves P(N(S)) trans ⊑ moves trans N(P(S)) by Rel.Lang.Tm.transLax_den
    -- Precompose the algebra inequality with each injection to get the premises of fold1Lax.
    theorem nonEmptyLaxHead(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ D, S' : A×D ⟶ D, T : D ⟶ B) if F(𝟙, T) [w, S] ⊑ [w', S'] T then w ⊑ w' T := calc
      w
        = := inlJunc(w, S)
      inl [w, S]
        = := inlJunc(𝟙 inl, (𝟙×T) inr)
      inl F(𝟙, T) [w, S]
        ⊑ := compMono(inl, F(𝟙, T) [w, S], [w', S'] T)
      inl [w', S'] T
        = := inlJunc(w', S')
      w' T
    theorem nonEmptyLaxTail(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ D, S' : A×D ⟶ D, T : D ⟶ B) if F(𝟙, T) [w, S] ⊑ [w', S'] T then (𝟙×T) S ⊑ S' T := calc
      (𝟙×T) S
        = := inrJunc(w, S)
      (𝟙×T) inr [w, S]
        = := inrJunc(𝟙 inl, (𝟙×T) inr)
      inr F(𝟙, T) [w, S]
        ⊑ := compMono(inr, F(𝟙, T) [w, S], [w', S'] T)
      inr [w', S'] T
        = := inrJunc(w', S')
      S' T
    theorem nonEmptyLax(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ D, S' : A×D ⟶ D, T : D ⟶ B) if F(𝟙, T) [w, S] ⊑ [w', S'] T then fold1(w, S) ⊑ fold1(w', S') T := calc
      fold1(w, S)
        ⊑ := fold1Lax
      fold1(w', S') T

    -- the relator laws of the restated `L⁺`, listFix's
    theorem plusComp(R : A ⟶ B, S : B ⟶ D) : L⁺(R S) = L⁺(R) L⁺(S) := calc
      L⁺(R S)
        = := lplusComp(R, S)
      L⁺(R) L⁺(S)
    theorem plusMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then L⁺(R) ⊑ L⁺(S) := calc
      L⁺(R)
        ⊑ := lplusMono(R, S)
      L⁺(S)
    theorem plusConv(R : A ⟶ B) : L⁺(R°) = L⁺(R)° := calc
      L⁺(R°)
        = := lplusConv(R)
      L⁺(R)°
    theorem plusId : L⁺(𝟙) = 𝟙 := calc
      L⁺(𝟙)
        = := lplusId
      𝟙
    theorem nComp(R : A ⟶ B, S : B ⟶ D) : N(R S) = N(R) N(S) := calc
      N(R S)
        = := Fcomp(R, S)
      N(R) N(S)
    theorem nMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then N(R) ⊑ N(S) := calc
      N(R)
        ⊑ := Lmono(R, S)
      N(S)
    theorem nConv(R : A ⟶ B) : N(R°) = N(R)° := calc
      N(R°)
        = := Lconv(R)
      N(R)°
    theorem nId : N(𝟙) = 𝟙 := calc
      N(𝟙)
        = := Lid
      𝟙
    -- `up`, `down` rotate, so each array has one image: `Λ` of each is total, and so is `Λ` of their union with `𝟙`
    theorem upDom : dom(Λ(up)) = 𝟙 by Rel.Lang.Tm.upDom_den
    theorem downDom : dom(Λ(down)) = 𝟙 by Rel.Lang.Tm.downDom_den
    theorem upIdDom : dom(Λ(up ∪ 𝟙)) = 𝟙 := calc
      dom(Λ(up ∪ 𝟙))
        = := lamUnionDom(up, 𝟙)
      𝟙
    -- `movesLax` by `lamLax` at `G = N(S)`, `φ = ψ = up ∪ 𝟙 ∪ down`: its premises from `listFix`'s `upLax`, `downLax`
    theorem movesTotal : dom(Λ(up ∪ 𝟙 ∪ down)) = 𝟙 := calc
      dom(Λ(up ∪ 𝟙 ∪ down))
        = := lamUnionDom(up ∪ 𝟙, down)
      𝟙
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

    -- `zipF` is lax natural in both places: `zip` is, and `F(R,S)` is `inl`, `inr` composed after `R`, `R×S`
    theorem sumMapJunc(R : A ⟶ B, S : D ⟶ E, T : B ⟶ G, U : E ⟶ G) : [R inl, S inr] [T, U] = [R T, S U] := calc
      [R inl, S inr] [T, U]
        = := juncComp(R inl, S inr, [T, U])
      [R inl [T, U], S inr [T, U]]
        = := inlJunc(T, U)
      [R T, S inr [T, U]]
        = := inrJunc(T, U)
      [R T, S U]
    theorem zipFLax2(R : A ⟶ B, S : D ⟶ E) : F(N(R),N(S)) zipF ⊑ zipF N(F(R,S)) := calc
      F(N(R),N(S)) zipF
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
      zipF N(F(R,S))
    -- `zipFLax2` at `R = 𝟙`: `F(R,S)` reads `R` twice (`R inl`, `(R×S) inr`), so `nId` rewrites each `𝟙` in its own step
    theorem zipFLax(S : B ⟶ D) : F(𝟙,N(S)) zipF ⊑ zipF N(F(𝟙,S)) := calc
      F(𝟙,N(S)) zipF
        := ≜ zipF
      [𝟙 inl, (𝟙×N(S)) inr] [N(inl), zip N(inr)]
        = := nId
      [N(𝟙) inl, (𝟙×N(S)) inr] [N(inl), zip N(inr)]
        = := nId
      [N(𝟙) inl, (N(𝟙)×N(S)) inr] [N(inl), zip N(inr)]
        := ≜ zipF
      F(N(𝟙),N(S)) zipF
        ⊑ := zipFLax2(𝟙, S)
      zipF N(F(𝟙,S))

    theorem setifyLax(S : A ⟶ B) : N(S) setify ⊑ setify P(S) := calc
      N(S) setify
        := ≜ setify
      N(S) Λ(∋)
        ⊑ := lamLax(N(S), ∋, ∋, S)
      Λ(∋) P(S)
        := ≜ setify
      setify P(S)

    -- `F(R,S) = [R inl, (R×S) inr]`: the junction absorbs `F(T,U)`, then `(R×S)(T×U)` is one product
    -- `F(R,S) = [R inl, ⟨π₁R, π₂S⟩ inr]`: the junction absorbs `F(T,U)`, then the two pairs compose into one
    theorem lpComp(R : A ⟶ B, S : D ⟶ E, T : B ⟶ G, U : E ⟶ H) : F(R,S) F(T,U) = F(R T, S U) := calc
      F(R,S) F(T,U)
        = := sumMapJunc(R, ⟨π₁ R, π₂ S⟩, T inl, ⟨π₁ T, π₂ U⟩ inr)
      [R T inl, ⟨π₁ R, π₂ S⟩ ⟨π₁ T, π₂ U⟩ inr]
        = := pairProdMap(π₁ R, π₂ S, T, U)
      F(R T, S U)
    theorem lpCompR(R : A ⟶ B, S : D ⟶ E, U : E ⟶ H) : F(R,S) F(𝟙,U) = F(R, S U) := calc
      F(R,S) F(𝟙,U)
        = := lpComp(R, S, 𝟙, U)
      F(R, S U)
    theorem lpCompL(R : A ⟶ B, S : D ⟶ E, U : G ⟶ D) : F(𝟙,U) F(R,S) = F(R, U S) := calc
      F(𝟙,U) F(R,S)
        = := lpComp(𝟙, U, R, S)
      F(R, U S)
    -- `C(X)` is `F(𝟙,X)` at `A = N(ℕ)`; the fusion calc cites it, because citing `lpCompR(𝟙, …)` inside that calc exceeds the heartbeat budget
    theorem nonEmptyComp(A : D ⟶ E, B : E ⟶ G) : C(A) C(B) = C(A B) := calc
      C(A) C(B)
        = := lpCompR(𝟙, A, B)
      C(A B)
    theorem unionTotal : dom(union) = 𝟙 := calc
      dom(union)
        := ≜ union
      dom(Λ(∋ ∋))
        = := lamCompDom(elems ∋, elems ∋)
      𝟙

    -- each member of a `P(S)`-image is an `S`-image of a member: the first half of Egli-Milner
    theorem pMem(S : A ⟶ B) : P(S) ∋(P(B)) ⊑ ∋(P(A)) S := calc
      P(S) ∋(P(B))
        := ≜ P
      ((∋(P(A)) S)/∋(P(B)) ∩ ((∋(P(B)) S°)/∋(P(A)))°) ∋(P(B))
        ⊑ := meetLe((∋(P(A)) S)/∋(P(B)), ((∋(P(B)) S°)/∋(P(A)))°)
      ((∋(P(A)) S)/∋(P(B))) ∋(P(B))
        ⊑ := divCompLe(∋(P(A)) S, ∋(P(B)))
      ∋(P(A)) S

    -- `unionLax` by `lamLax` at `G = P(P(S))`, `φ = ψ = ∋ ∋`: its premises from `pMem`, `pConv`
    theorem unionPre(S : A ⟶ B) : P(P(S)) (∋(P(P(B))) ∋(P(B))) ⊑ (∋(P(P(A))) ∋(P(A))) S := calc
      P(P(S)) (∋(P(P(B))) ∋(P(B)))
        ⊑ := pMem(P(S))
      ∋(P(P(A))) P(S) ∋(P(B))
        ⊑ := pMem(S)
      (∋(P(P(A))) ∋(P(A))) S
    theorem unionPreC(S : A ⟶ B) : P(P(S))° (∋(P(P(A))) ∋(P(A))) ⊑ (∋(P(P(B))) ∋(P(B))) S° := calc
      P(P(S))° (∋(P(P(A))) ∋(P(A)))
        = := pConv(P(S))
      P(P(S)°) ∋(P(P(A))) ∋(P(A))
        ⊑ := pMem(P(S)°)
      ∋ P(S)° ∋
        = := pConv(S)
      ∋(P(P(B))) P(S°) ∋(P(A))
        ⊑ := pMem(S°)
      (∋(P(P(B))) ∋(P(B))) S°
    theorem unionLax(S : A ⟶ B) : P(P(S)) union ⊑ union P(S) := calc
      P(P(S)) union
        := ≜ union
      P(P(S)) Λ(∋ ∋)
        ⊑ := lamLax(P(P(S)), ∋(P(P(B))) ∋(P(B)), ∋(P(P(A))) ∋(P(A)), S)
      Λ(∋ ∋) P(S)
        := ≜ union
      union P(S)
    -- `cpLax` by `lamLax` at `G = F(R,P(S))`, `φ = ψ = F(𝟙,∋)`: its premises from `pMem` in `F`'s second place
    theorem cpTotal : dom(cp) = 𝟙 by Rel.Lang.Tm.cpTotal_den
    theorem cpPre(R : A ⟶ B, S : D ⟶ E) : F(R,P(S)) F(𝟙,∋(P(E))) ⊑ F(𝟙,∋(P(D))) F(R,S) := calc
      F(R,P(S)) F(𝟙,∋(P(E)))
        = := lpCompR(R, P(S), ∋(P(E)))
      F(R, P(S) ∋(P(E)))
        ⊑ := pMem(S)
      F(R, ∋(P(D)) S)
        = := lpCompL(R, S, ∋(P(D)))
      F(𝟙,∋(P(D))) F(R,S)
    -- stated at `F(R°,P(S)°)`, how a row reads `F(R,P(S))°`; `lamLax`'s `G°` meets it with `°` pushed into `F`
    theorem cpPreC(R : A ⟶ B, S : D ⟶ E) : F(R°,P(S)°) F(𝟙,∋(P(D))) ⊑ F(𝟙,∋(P(E))) F(R°,S°) := calc
      F(R°,P(S)°) F(𝟙,∋(P(D)))
        = := pConv(S)
      F(R°,P(S°)) F(𝟙,∋(P(D)))
        = := lpCompR(R°, P(S°), ∋(P(D)))
      F(R°, P(S°) ∋(P(D)))
        ⊑ := pMem(S°)
      F(R°, ∋(P(E)) S°)
        = := lpCompL(R°, S°, ∋(P(E)))
      F(𝟙,∋(P(E))) F(R°,S°)
    theorem cpLax(R : A ⟶ B, S : D ⟶ E) : F(R,P(S)) cp ⊑ cp P(F(R,S)) := calc
      F(R,P(S)) cp
        := ≜ cp
      F(R,P(S)) Λ(F(𝟙,∋(P(E))))
        ⊑ := lamLax(F(R,P(S)), F(𝟙,∋(P(E))), F(𝟙,∋(P(D))), F(R,S))
      Λ(F(𝟙,∋(P(D)))) P(F(R,S))
        := ≜ cp
      cp P(F(R,S))
    -- Naturality of the algebra (listFix's `alNat`) lifts through the power relator.
    theorem pAl(R : A ⟶ B) : P(F(R,L⁺(R))) P(al) = P(al) P(L⁺(R)) := calc
      P(F(R,L⁺(R))) P(al)
        = := pComp(F(R,L⁺(R)), al)
      P(F(R,L⁺(R)) al)
        = := alNat(R)
      P(al L⁺(R))
        = := pComp(al, L⁺(R))
      P(al) P(L⁺(R))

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

    theorem zipCompIn(R : A ⟶ B) : N(F(R, P(L⁺(R)))) N(cp P(al)) = N(F(R, P(L⁺(R))) (cp P(al))) := calc
      N(F(R, P(L⁺(R)))) N(cp P(al))
        = := nComp(F(R, P(L⁺(R))), cp P(al))
      N(F(R, P(L⁺(R))) (cp P(al)))
    theorem zipCompOut(R : A ⟶ B) : N((cp P(al)) P(L⁺(R))) = N(cp P(al)) N(P(L⁺(R))) := calc
      N((cp P(al)) P(L⁺(R)))
        = := nComp(cp P(al), P(L⁺(R)))
      N(cp P(al)) N(P(L⁺(R)))

    -- The right factor is lax natural by the laws of zipF, cp and P(al).
    theorem zipLax(R : A ⟶ B) : F(N(R), N(P(L⁺(R)))) zipF N(cp P(al)) ⊑ zipF N(cp P(al)) N(P(L⁺(R))) := calc
      F(N(R), N(P(L⁺(R)))) zipF N(cp P(al))
        ⊑ := zipFLax2(R, P(L⁺(R)))
      zipF N(F(R, P(L⁺(R)))) N(cp P(al))
        = := zipCompIn(R)
      zipF N(F(R, P(L⁺(R))) (cp P(al)))
        ⊑ := cpLax(R, L⁺(R))
      zipF N(cp P(F(R, L⁺(R))) P(al))
        = := pAl(R)
      zipF N((cp P(al)) P(L⁺(R)))
        = := zipCompOut(R)
      zipF N(cp P(al)) N(P(L⁺(R)))

    -- `gen` is lax natural (p.180), each factor by its law and `F` a functor in both places
    -- split from `genLax`: the two halves as one calc exceed the elaboration limit
    theorem genLaxStep(R : A ⟶ B) : F(N(R), N(P(L⁺(R)))) gen ⊑ F(𝟙, moves trans N(union)) F(N(R), N(P(L⁺(R)))) zipF N(cp P(al)) := calc
      F(N(R), N(P(L⁺(R)))) gen
        := ≜ gen
      F(N(R), N(P(L⁺(R)))) F(𝟙, moves trans N(union)) zipF N(cp P(al))
        = := lpCompR(N(R), N(P(L⁺(R))), moves trans N(union))
      F(N(R), N(P(L⁺(R))) moves trans N(union)) zipF N(cp P(al))
        ⊑ := stepLax(L⁺(R))
      F(N(R), moves trans N(union) N(P(L⁺(R)))) zipF N(cp P(al))
        = := lpCompL(N(R), N(P(L⁺(R))), moves trans N(union))
      F(𝟙, moves trans N(union)) F(N(R), N(P(L⁺(R)))) zipF N(cp P(al))
    theorem genLax(R : A ⟶ B) : F(N(R), N(P(L⁺(R)))) gen ⊑ gen N(P(L⁺(R))) := calc
      F(N(R), N(P(L⁺(R)))) gen
        ⊑ := genLaxStep(R)
      F(𝟙, moves trans N(union)) F(N(R), N(P(L⁺(R)))) zipF N(cp P(al))
        ⊑ := zipLax(R)
      F(𝟙, moves trans N(union)) zipF N(cp P(al)) N(P(L⁺(R)))
        := ≜ gen
      gen N(P(L⁺(R)))

    theorem collectEst(S : A ⟶ A) : N(elems est(S)) est(S) ⊑ setify (P(elems est(S)) (elems est(S))) by Rel.Lang.Tm.collectEst_den

    -- `R` relates only non-empty tails, so every tail beside the cheapest is non-empty and `P(al)` images them all
    theorem alpha713 if F(𝟙,R) ⊑ al R al° then F(𝟙,elems est(R)) al ⊑ cp P(al) elems est(R) by Rel.Lang.Tm.alpha713NonEmpty_den

    -- `fusion` (p.183), `T = F(elems est(R))`, opened at `Q` by its definition
    theorem fusion if F(𝟙,R) ⊑ al R al°, R R ⊑ R then F(𝟙, N(elems est(R))) Q ⊑ gen N(elems est(R)) := calc
      F(𝟙, N(elems est(R))) Q
        := ≜ Q
      F(𝟙, N(elems est(R))) F(𝟙, moves trans N(elems est(R))) zipF N(al)
        = := nonEmptyComp(N(elems est(R)), moves trans N(elems est(R)))
      F(𝟙, N(elems est(R)) moves trans N(elems est(R))) zipF N(al)
        ⊑ := movesLax(elems est(R))
      F(𝟙, moves P(N(elems est(R))) trans N(elems est(R))) zipF N(al)
        ⊑ := transLax(elems est(R))
      F(𝟙, moves trans N(P(elems est(R))) N(elems est(R))) zipF N(al)
        = := Fcomp(P(elems est(R)), elems est(R))
      F(𝟙, moves trans N(P(elems est(R)) elems est(R))) zipF N(al)
        ⊑ := pEst(R)
      F(𝟙, moves trans N(union elems est(R))) zipF N(al)
        = := Fcomp(union, elems est(R))
      F(𝟙, moves trans N(union) N(elems est(R))) zipF N(al)
        = := nonEmptyComp(moves trans N(union), N(elems est(R)))
      F(𝟙, moves trans N(union)) F(𝟙, N(elems est(R))) zipF N(al)
        ⊑ := zipFLax(elems est(R))
      F(𝟙, moves trans N(union)) zipF N(F(𝟙, elems est(R))) N(al)
        = := Fcomp(F(𝟙, elems est(R)), al)
      F(𝟙, moves trans N(union)) zipF N(F(𝟙, elems est(R)) al)
        ⊑ := alpha713
      F(𝟙, moves trans N(union)) zipF N((cp P(al)) (elems est(R)))
        = := Fcomp(cp P(al), elems est(R))
      F(𝟙, moves trans N(union)) zipF N(cp P(al)) N(elems est(R))
        := ≜ gen
      gen N(elems est(R))

    theorem qfoldLe if F(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold ⊑ genFold N(elems est(R)) := calc
      qFold
        := ≜ qFold
      cata(Q)
        ⊑ := foldLax(Q, gen, N(elems est(R)))
      cata(gen) N(elems est(R))
        := ≜ genFold
      genFold N(elems est(R))

    theorem cylLaws if F(𝟙,R) ⊑ al R al°, R R ⊑ R then qFold est(R) ⊑ paths elems est(R) := calc
      qFold est(R)
        ⊑ := qfoldLe
      genFold N(elems est(R)) est(R)
        ⊑ := collectEst(R)
      genFold setify P(elems est(R)) elems est(R)
        ⊑ := pEst(R)
      genFold setify union elems est(R)
        := ≜ paths
      paths elems est(R)

end Rel.Programs
