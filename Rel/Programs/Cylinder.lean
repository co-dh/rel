import Rel.Programs.Prelude
import Rel.Programs.ListFix
import Rel.Lang.Laws.ListFix

/-! # Shortest paths on a cylinder

B&dM §7.4 (diag/aop/07-optimisation.typ, "Shortest paths on a cylinder", the `Vec` version): a matrix of `m` columns of
`n` squares is `[[N]]`, a path is `[N]`, the `p` candidate paths into a row are `[[N]]`; every count is the array's
length, so `τ` and `cons` of the book's sum functor are `τ` and `cons` of the prelude. `gen` extends every candidate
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
    cp : A×[B] ⟶ [A×B] ≜ Λ(𝟙×∋)    -- B&dM p.126 cp(F) ≜ Λ(F(𝟙,∋)) at F(A,X) = A×X: the square paired with each candidate
    trans : μ(NE([A])) ⟶ [[A]] ≜ ⦇list(τ), zip list(cons)⦈    -- B&dM p.269: the rows laid out as columns, cut at the shortest

    /- `gen` (table `vec-defn-cyl`): the new column's squares each in front of every candidate path of their three
       neighbours. `⦇gen⦈` and `⦇Q⦈` are folds over the non-empty array of columns, from the last column (one
       one-square path per square, the base case `list(τ τ)`, `list(τ)`) to the first. -/

    gen : [A]×[[[A]]] ⟶ [[[A]]] ≜ (𝟙×(moves trans list(concat)))zip list(cp list(cons))
    genFold : μ(NE([A])) ⟶ [[[A]]] ≜ ⦇list(τ τ), gen⦈
    paths : μ(NE([A])) ⟶ [[A]] ≜ genFold concat

    R : [N] ⟶ [N] ≜ sum ≤ sum°                    -- a path is R-below another when its cost is at most the other's
    Q : [N]×[[N]] ⟶ [[N]] ≜ (𝟙×(moves trans list(est(R))))zip list(cons)
    qFold : μ(NE([N])) ⟶ [[N]] ≜ ⦇list(τ), Q⦈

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

    theorem estConcat(S : A ⟶ A) if S S ⊑ S then list(est(S)) est(S) ⊑ concat est(S) by Rel.Lang.Tm.estConcat_den
    test x qFold ⊑ x genFold list(est(R))
    test c list(est(R)) est(R) ⊑ c concat est(R)

    /- B&dM p.183 (7.13) on `Vec`: the new square in front of each of the candidates and then the cheapest of them is
       beaten by the cheapest first (`cyl_7_13`); with `zip`, `trans` and `moves` lax natural it is `fusion`. -/

    theorem cons713 if (𝟙×R) ⊑ cons R cons° then (𝟙×est(R))cons ⊑ cp list(cons) est(R) by Rel.Lang.Tm.cons713_den
    test w (𝟙×list(est(R)))Q ⊑ w gen list(est(R))

    /- The laws `fusion` cites besides `cons713` and `estConcat`: `×` and `F` are functors, and `moves`, `trans`, `zip`
       are lax natural (a natural function `η` has `list(S) η ⊑ η G(S)`). -/

    theorem prodComp(A : C ⟶ D, B : D ⟶ E) : (𝟙×A)(𝟙×B) = (𝟙×(A B)) by Rel.Lang.Tm.prodComp_den
    theorem movesLax(S : A ⟶ B) : list(S) moves ⊑ moves list(list(S)) by Rel.Lang.Tm.movesLax_den
    -- stays here: a premise of `fold1Lax` is looked up in the program of the calc (`transNat`), not in `listFix`
    theorem transW(S : A ⟶ B) : list(S) list(τ) ⊑ list(τ) list(list(S)) := calc
      list(S) list(τ)
        = := Fcomp(S, τ)
      list(S τ)
        = := tauNat
      list(τ list(S))
        = := Fcomp(τ, list(S))
      list(τ) list(list(S))
    theorem transS(S : A ⟶ B) : (𝟙×list(list(S))) (list(S)×𝟙) zip list(cons) ⊑ zip list(cons) list(list(S)) := calc
      (𝟙×list(list(S))) (list(S)×𝟙) zip list(cons)
        = := prodCross(list(S), list(list(S)))
      (list(S)×list(list(S))) zip list(cons)
        ⊑ := zipLax2(S, list(S))
      zip list(S×list(S)) list(cons)
        = := Fcomp(S×list(S), cons)
      zip list((S×list(S)) cons)
        = := consNat
      zip list(cons list(S))
        = := Fcomp(cons, list(S))
      zip list(cons) list(list(S))
    theorem transNat(S : A ⟶ B) : list(list(S)) trans ⊑ trans list(list(S)) := calc
      list(list(S)) trans
        := ≜ trans
      list(list(S)) fold1(list(τ), zip list(cons))
        = := fold1Fmap(list(S), list(τ), zip list(cons))
      fold1(list(S) list(τ), (list(S)×𝟙) zip list(cons))
        ⊑ := fold1Lax(list(S) list(τ), (list(S)×𝟙) zip list(cons), list(τ), zip list(cons), list(list(S)))
      fold1(list(τ), zip list(cons)) list(list(S))
        := ≜ trans
      trans list(list(S))
    theorem zipLax(S : A ⟶ B) : (𝟙×list(S)) zip ⊑ zip list(𝟙×S) by Rel.Lang.Tm.zipLax_den

    theorem fusion if (𝟙×R) ⊑ cons R cons°, R R ⊑ R then (𝟙×list(est(R)))Q ⊑ gen list(est(R)) := calc
      (𝟙×list(est(R)))Q
        := ≜ Q
      (𝟙×list(est(R))) (𝟙×(moves trans list(est(R)))) zip list(cons)
        = := prodComp(list(est(R)), moves trans list(est(R)))
      (𝟙×(list(est(R)) moves trans list(est(R)))) zip list(cons)
        ⊑ := movesLax(est(R))
      (𝟙×(moves list(list(est(R))) trans list(est(R)))) zip list(cons)
        ⊑ := transNat(est(R))
      (𝟙×(moves trans list(list(est(R))) list(est(R)))) zip list(cons)
        = := Fcomp(list(est(R)), est(R))
      (𝟙×(moves trans list(list(est(R)) est(R)))) zip list(cons)
        ⊑ := estConcat(R)
      (𝟙×(moves trans list(concat est(R)))) zip list(cons)
        = := Fcomp(concat, est(R))
      (𝟙×(moves trans list(concat) list(est(R)))) zip list(cons)
        = := prodComp(moves trans list(concat), list(est(R)))
      (𝟙×(moves trans list(concat)))(𝟙×list(est(R))) zip list(cons)
        ⊑ := zipLax(est(R))
      (𝟙×(moves trans list(concat))) zip list(𝟙×est(R)) list(cons)
        = := Fcomp(𝟙×est(R), cons)
      (𝟙×(moves trans list(concat))) zip list((𝟙×est(R))cons)
        ⊑ := cons713
      (𝟙×(moves trans list(concat))) zip list(cp list(cons) est(R))
        = := Fcomp(cp list(cons), est(R))
      (𝟙×(moves trans list(concat))) zip list(cp list(cons)) list(est(R))
        = := ≜ gen
      gen list(est(R))

    -- the base case of the fold, `tauEst` (listFix)
    theorem tauEstR : list(τ) ⊑ list(τ τ) list(est(R)) := calc
      list(τ)
        ⊑ := tauEst(R)
      list(τ τ) list(est(R))

    theorem qfoldLe if (𝟙×R) ⊑ cons R cons°, R R ⊑ R then qFold ⊑ genFold list(est(R)) := calc
      qFold
        := ≜ qFold
      fold1(list(τ), Q)
        ⊑ := fold1Lax(list(τ), Q, list(τ τ), gen, list(est(R)))
      fold1(list(τ τ), gen) list(est(R))
        := ≜ genFold
      genFold list(est(R))

    -- `qfoldLe`'s premises of `fold1Lax` are `tauEstR` (base case) and `fusion` (step), under the hypotheses `fusion` and `estConcat` take of `R`
    theorem cylLaws if (𝟙×R) ⊑ cons R cons°, R R ⊑ R then qFold est(R) ⊑ paths est(R) := calc
      qFold est(R)
        ⊑ := qfoldLe
      genFold list(est(R)) est(R)
        ⊑ := estConcat(R)
      genFold concat est(R)
        = := ≜ paths
      paths est(R)
    test x qFold est(R) ⊑ x paths est(R)



end Rel.Programs
