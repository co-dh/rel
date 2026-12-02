import Rel.Programs.Prelude
import Rel.Programs.ListFix
import Rel.Lang.Laws.ListFix

/-! # Shortest paths on a cylinder

B&dM §7.4 (diag/aop/07-optimisation.typ, "Shortest paths on a cylinder", the `Vec` version): a matrix of `m` columns of
`n` squares is `[[N]]`, a path is `[N]`, the `p` candidate paths into a row are `[[N]]`; every count is the array's
length, so `τ elems` and `cons` of the book's sum functor are `τ elems` and `cons` of the prelude. `gen` extends every candidate
path by one column; `Q` keeps one path per square. `cp` is the book's `Λ(𝟙×∋)`, so a square's candidates are sorted. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.listFix in
rel_program cylinder where
    obj N = 0…40                                  -- the squares and their sums, non-negative
    obj NE(A, X) = A + (A×X)                      -- the non-empty list `μ(NE(A))`: `A` alone, or `A` in front of the rest

    /- The moves of a row: rotate it up, leave it, rotate it down (`moves(x) = (up(x), x, down(x))`, a 3×n matrix), and
       the book's transpose `trans : PNX ⟶ NPX` (p.180, `trans{(a,b,c),(x,y,z)} = ({a,x},{b,y},{c,z})`): entry `k`, for
       each position `k` of the first row, is the set `Λ` of the `k`-th components; `ix` relates a row to each
       `(k, x)` with `x` at position `k`. `P` is the power relator of B&dM §5.4 (Egli-Milner). -/

    moves : [A] ⟶ [[A]] ≜ ⟦up, 𝟙, down⟧
    cp : A×[B] ⟶ [A×B] ≜ Λ(𝟙×∋) elems    -- B&dM p.126 cp(F) ≜ Λ(F(𝟙,∋)) at F(A,X) = A×X: the square paired with each candidate
    trans : [[A]] ⟶ [[A]] ≜ fold1(L(τ elems), zip L(cons))   -- B&dM p.269: the rows laid out as columns, cut at the shortest

    /- `gen` (table `vec-defn-cyl`): the new column's squares each in front of every candidate path of their three
       neighbours. `⦇gen⦈` and `⦇Q⦈` are folds over the non-empty array of columns, from the last column (one
       one-square path per square, the base case `L(τ elems τ elems)`, `L(τ elems)`) to the first. -/

    gen : [A]×[[[A]]] ⟶ [[[A]]] ≜ (𝟙×(moves trans L(concat)))zip L(cp L(cons))
    genFold : [[A]] ⟶ [[[A]]] ≜ fold1(L(τ elems τ elems), gen)
    paths : [[A]] ⟶ [[A]] ≜ genFold concat

    R : [N] ⟶ [N] ≜ sum ≤ sum°                    -- a path is R-below another when its cost is at most the other's
    Q : [N]×[[N]] ⟶ [[N]] ≜ (𝟙×(moves trans L(est(R))))zip L(cons)
    qFold : [[N]] ⟶ [[N]] ≜ fold1(L(τ elems), Q)

    /- The run of the book on the columns `1 2 3 4` and `5 6 7 8` (m = 2, n = 4, p = 3). -/

    obj K = {a}
    row : K ⟶ [N] ≜ {(a,5 6 7 8)}
    test row moves = {(a,[6 7 8 5] [5 6 7 8] [8 5 6 7])}
    test row moves trans ={(a,[6 5 8] [7 6 5] [8 7 6] [5 8 7])}

    x : K ⟶ [[N]] ≜ {(a,[1 2 3 4] [5 6 7 8])}
    y : K ⟶ [[N]] ≜ {(a,[[5 6 7 8]])}

    /- `vec-fold-step`: the last column alone, each square its own one-square path. -/

    test y genFold = {(a,[[5]] [[6]] [[7]] [[8]])}
    test y qFold = {(a,[5] [6] [7] [8])}

    /- `vec-step`: one `gen` on the column `1 2 3 4` and that fold (`c`), then the whole fold and its paths. -/

    c : K ⟶ [[[N]]] ≜ y genFold
    w : K ⟶ [N]×[[[N]]] ≜ ⟨x at(0), c⟩
    test w gen = {(a,[[1 5] [1 6] [1 8]] [[2 5] [2 6] [2 7]] [[3 6] [3 7] [3 8]] [[4 5] [4 7] [4 8]])}
    test x genFold = {(a,[[1 5] [1 6] [1 8]] [[2 5] [2 6] [2 7]] [[3 6] [3 7] [3 8]] [[4 5] [4 7] [4 8]])}
    test x paths = {(a,[1 5] [1 6] [1 8] [2 5] [2 6] [2 7] [3 6] [3 7] [3 8] [4 5] [4 7] [4 8])}

    /- `vec-q-step`: the greedy fold keeps one path per square (`run_kept`), the cheapest of those costs 6 (`run_cyl`). -/

    test x qFold = {(a,[1 5] [2 5] [3 6] [4 5])}
    test x qFold est(R) = {(a,1 5)}
    test x qFold est(R) sum = {(a,6)}
    test x paths est(R) = {(a,1 5)}

    /- B&dM p.182, the three laws behind `cyl_laws`: the greedy path is among the generated (`Qfold_le_genFold`), and a
       cheapest of the rows' cheapest is a cheapest of the laid end to end (`est_concat`, `R` transitive). -/

    theorem estConcat(S : A ⟶ A) if S S ⊑ S then L(est(S)) est(S) ⊑ concat est(S) by Rel.Lang.Tm.estConcat_den
    test x qFold ⊑ x genFold L(est(R))
    test c L(est(R)) est(R) ⊑ c concat est(R)

    /- B&dM p.183 (7.13) on `Vec`: the new square in front of each of the candidates and then the cheapest of them is
       beaten by the cheapest first (`cyl_7_13`); with `zip`, `trans` and `moves` lax natural it is `fusion`. -/

    theorem cons713 if (𝟙×R) ⊑ cons R cons° then (𝟙×est(R))cons ⊑ cp L(cons) est(R) by Rel.Lang.Tm.cons713_den
    test w (𝟙×L(est(R)))Q ⊑ w gen L(est(R))

    /- The laws `fusion` cites besides `cons713` and `estConcat`: `×` and `F` are functors, and `moves`, `trans`, `zip`
       are lax natural (a natural function `η` has `L(S) η ⊑ η G(S)`). -/

    theorem prodComp(A : C ⟶ D, B : D ⟶ E) : (𝟙×A)(𝟙×B) = (𝟙×(A B)) by Rel.Lang.Tm.prodComp_den
    theorem movesLax(S : A ⟶ B) : L(S) moves ⊑ moves L(L(S)) by Rel.Lang.Tm.movesLax_den
    -- stays here: a premise of `fold1Lax` is looked up in the program of the calc (`transNat`), not in `listFix`
    theorem transW(S : A ⟶ B) : L(S) L(τ elems) ⊑ L(τ elems) L(L(S)) := calc
      L(S) L(τ elems)
        = := Fcomp(S, τ elems)
      L(S τ elems)
        = := tauNat
      L(τ elems L(S))
        = := Fcomp(τ elems, L(S))
      L(τ elems) L(L(S))
    theorem transS(S : A ⟶ B) : (𝟙×L(L(S))) (L(S)×𝟙) zip L(cons) ⊑ zip L(cons) L(L(S)) := calc
      (𝟙×L(L(S))) (L(S)×𝟙) zip L(cons)
        = := prodCross(L(S), L(L(S)))
      (L(S)×L(L(S))) zip L(cons)
        ⊑ := zipLax2(S, L(S))
      zip L(S×L(S)) L(cons)
        = := Fcomp(S×L(S), cons)
      zip L((S×L(S)) cons)
        = := consNat
      zip L(cons L(S))
        = := Fcomp(cons, L(S))
      zip L(cons) L(L(S))
    theorem transNat(S : A ⟶ B) : L(L(S)) trans ⊑ trans L(L(S)) := calc
      L(L(S)) trans
        := ≜ trans
      L(L(S)) fold1(L(τ elems), zip L(cons))
        = := fold1Fmap(L(S), L(τ elems), zip L(cons))
      fold1(L(S) L(τ elems), (L(S)×𝟙) zip L(cons))
        ⊑ := fold1Lax(L(S) L(τ elems), (L(S)×𝟙) zip L(cons), L(τ elems), zip L(cons), L(L(S)))
      fold1(L(τ elems), zip L(cons)) L(L(S))
        := ≜ trans
      trans L(L(S))
    theorem zipLax(S : A ⟶ B) : (𝟙×L(S)) zip ⊑ zip L(𝟙×S) by Rel.Lang.Tm.zipLax_den

    theorem fusion if (𝟙×R) ⊑ cons R cons°, R R ⊑ R then (𝟙×L(est(R)))Q ⊑ gen L(est(R)) := calc
      (𝟙×L(est(R)))Q
        := ≜ Q
      (𝟙×L(est(R))) (𝟙×(moves trans L(est(R)))) zip L(cons)
        = := prodComp(L(est(R)), moves trans L(est(R)))
      (𝟙×(L(est(R)) moves trans L(est(R)))) zip L(cons)
        ⊑ := movesLax(est(R))
      (𝟙×(moves L(L(est(R))) trans L(est(R)))) zip L(cons)
        ⊑ := transNat(est(R))
      (𝟙×(moves trans L(L(est(R))) L(est(R)))) zip L(cons)
        = := Fcomp(L(est(R)), est(R))
      (𝟙×(moves trans L(L(est(R)) est(R)))) zip L(cons)
        ⊑ := estConcat(R)
      (𝟙×(moves trans L(concat est(R)))) zip L(cons)
        = := Fcomp(concat, est(R))
      (𝟙×(moves trans L(concat) L(est(R)))) zip L(cons)
        = := prodComp(moves trans L(concat), L(est(R)))
      (𝟙×(moves trans L(concat)))(𝟙×L(est(R))) zip L(cons)
        ⊑ := zipLax(est(R))
      (𝟙×(moves trans L(concat))) zip L(𝟙×est(R)) L(cons)
        = := Fcomp(𝟙×est(R), cons)
      (𝟙×(moves trans L(concat))) zip L((𝟙×est(R))cons)
        ⊑ := cons713
      (𝟙×(moves trans L(concat))) zip L(cp L(cons) est(R))
        = := Fcomp(cp L(cons), est(R))
      (𝟙×(moves trans L(concat))) zip L(cp L(cons)) L(est(R))
        = := ≜ gen
      gen L(est(R))

    -- the base case of the fold, `tauEst` (listFix)
    theorem tauEstR : L(τ elems) ⊑ L(τ elems τ elems) L(est(R)) := calc
      L(τ elems)
        ⊑ := tauEst(R)
      L(τ elems τ elems) L(est(R))

    theorem qfoldLe if (𝟙×R) ⊑ cons R cons°, R R ⊑ R then qFold ⊑ genFold L(est(R)) := calc
      qFold
        := ≜ qFold
      fold1(L(τ elems), Q)
        ⊑ := fold1Lax(L(τ elems), Q, L(τ elems τ elems), gen, L(est(R)))
      fold1(L(τ elems τ elems), gen) L(est(R))
        := ≜ genFold
      genFold L(est(R))

    -- `qfoldLe`'s premises of `fold1Lax` are `tauEstR` (base case) and `fusion` (step), under the hypotheses `fusion` and `estConcat` take of `R`
    theorem cylLaws if (𝟙×R) ⊑ cons R cons°, R R ⊑ R then qFold est(R) ⊑ paths est(R) := calc
      qFold est(R)
        ⊑ := qfoldLe
      genFold L(est(R)) est(R)
        ⊑ := estConcat(R)
      genFold concat est(R)
        = := ≜ paths
      paths est(R)
    test x qFold est(R) ⊑ x paths est(R)



end Rel.Programs
