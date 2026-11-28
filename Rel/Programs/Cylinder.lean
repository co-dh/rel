import Rel.Programs.Prelude
import Rel.Lang.Laws.Cylinder

/-! # Shortest paths on a cylinder

B&dM §7.4 (diag/aop/07-optimisation.typ, "Shortest paths on a cylinder", the `Vec` version): a matrix of `m` columns of
`n` squares is `[[N]]`, a path is `[N]`, the `p` candidate paths into a row are `[[N]]`; every count is the array's
length, so `τ` and `cons` of the book's sum functor are `τ` and `cons` of the prelude. `gen` extends every candidate
path by one column; `Q` keeps one path per square. `cp` is the book's `Λ(𝟙×∋)`, so a square's candidates are sorted. -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program cylinder where
    obj N = 0…40                                  -- the squares and their sums, non-negative

    /- The moves of a row: rotate it up, leave it, rotate it down (`moves(x) = (up(x), x, down(x))`, a 3×n matrix), and
       the book's transpose `trans : PNX ⟶ NPX` (p.180, `trans{(a,b,c),(x,y,z)} = ({a,x},{b,y},{c,z})`): entry `k`, for
       each position `k` of the first row, is the set `Λ` of the `k`-th components; `ix` relates a row to each
       `(k, x)` with `x` at position `k`. `P` is the power relator of B&dM §5.4 (Egli-Milner). -/

    up : [α] ⟶ [α] ≜ ⟨tail, head τ⟩cat
    down : [α] ⟶ [α] ≜ ⟨last τ, init⟩cat
    moves : [α] ⟶ [[α]] ≜ ⟨up τ, ⟨τ, down τ⟩cat⟩cat
    cp : α×[β] ⟶ [α×β] ≜ Λ(𝟙×∋)    -- B&dM p.126 cp(F) ≜ Λ(F(𝟙,∋)) at F(A,X) = A×X: the square paired with each candidate
    trans : [[α]] ⟶ [[α]] ≜ ⟨𝟙, head positions(𝟙)⟩cp F(Λ(flat(∋ ix))) where ix ≜ cat° ⟨π₁ length, π₂ at(0)⟩
    P(S : α ⟶ β) : [α] ⟶ [β] ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°   -- each member of the target has an S-preimage in the source, and each of the source an S-image in the target

    /- `gen` (table `vec-defn-cyl`): the new column's squares each in front of every candidate path of their three
       neighbours. `⦇gen⦈` and `⦇Q⦈` are folds over the non-empty array of columns, from the last column (one
       one-square path per square, `F(τ τ)`, `F(τ)`: the step on the empty accumulator) to the first. -/

    gen : [α]×[[[α]]] ⟶ [[[α]]] ≜ (𝟙×(moves trans F(concat)))zip F(cp F(cons))
    genStep : [α]×[[[α]]] ⟶ [[[α]]] ≜ (dom(π₂ head)gen) ∪ ((𝟙 − dom(π₂ head))π₁ F(τ τ))
    genFold : [[α]] ⟶ [[[α]]] ≜ ⦇[nil, genStep]⦈ʳ
    paths : [[α]] ⟶ [[α]] ≜ genFold concat

    R : [N] ⟶ [N] ≜ sum ≤ sum°                    -- a path is R-below another when its cost is at most the other's
    Q : [N]×[[N]] ⟶ [[N]] ≜ (𝟙×(moves trans F(est(R))))zip F(cons)
    qStep : [N]×[[N]] ⟶ [[N]] ≜ (dom(π₂ head)Q) ∪ ((𝟙 − dom(π₂ head))π₁ F(τ))
    qFold : [[N]] ⟶ [[N]] ≜ ⦇[nil, qStep]⦈ʳ

    /- The run of the book on the columns `1 2 3 4` and `5 6 7 8` (m = 2, n = 4, p = 3). -/

    obj K = {a}
    row : K ⟶ [N] ≜ {(a,5 6 7 8)}
    test row moves = {(a,[6 7 8 5] [5 6 7 8] [8 5 6 7])}
    test row moves trans = {(a,[5 6 8] [5 6 7] [6 7 8] [5 7 8])}

    x : K ⟶ [[N]] ≜ {(a,[1 2 3 4] [5 6 7 8])}
    y : K ⟶ [[N]] ≜ {(a,[[5 6 7 8]])}

    /- `vec-fold-step`: the last column alone, each square its own one-square path. -/

    test y genFold = {(a,[[5]] [[6]] [[7]] [[8]])}
    test y qFold = {(a,[5] [6] [7] [8])}

    /- `vec-step`: one `gen` on the column `1 2 3 4` and that fold, stage by stage. -/

    c : K ⟶ [[[N]]] ≜ y genFold
    w : K ⟶ [N]×[[[N]]] ≜ ⟨x head, c⟩
    test c moves = {(a,[[[6]] [[7]] [[8]] [[5]]] [[[5]] [[6]] [[7]] [[8]]] [[[8]] [[5]] [[6]] [[7]]])}
    test c moves trans = {(a,[[[5]] [[6]] [[8]]] [[[5]] [[6]] [[7]]] [[[6]] [[7]] [[8]]] [[[5]] [[7]] [[8]]])}
    test w π₂ moves trans F(concat) = {(a,[[5] [6] [8]] [[5] [6] [7]] [[6] [7] [8]] [[5] [7] [8]])}
    test w gen = {(a,[[1 5] [1 6] [1 8]] [[2 5] [2 6] [2 7]] [[3 6] [3 7] [3 8]] [[4 5] [4 7] [4 8]])}

    /- The defining equation of the folds at the first column (`cons_genFold`), and the whole fold. -/

    test x genFold = x ⟨head, tail genFold⟩gen
    test x qFold = x ⟨head, tail qFold⟩Q
    test x genFold = {(a,[[1 5] [1 6] [1 8]] [[2 5] [2 6] [2 7]] [[3 6] [3 7] [3 8]] [[4 5] [4 7] [4 8]])}
    test x paths = {(a,[1 5] [1 6] [1 8] [2 5] [2 6] [2 7] [3 6] [3 7] [3 8] [4 5] [4 7] [4 8])}

    /- `vec-q-step`: the greedy fold keeps one path per square (`run_kept`), the cheapest of those costs 6 (`run_cyl`). -/

    test x qFold = {(a,[1 5] [2 5] [3 6] [4 5])}
    test x qFold est(R) = {(a,1 5)}
    test x qFold est(R) sum = {(a,6)}
    test x paths est(R) = {(a,1 5)}

    /- B&dM p.182, the three laws behind `cyl_laws`: the greedy path is among the generated (`Qfold_le_genFold`), and a
       cheapest of the rows' cheapest is a cheapest of the laid end to end (`est_concat`, `R` transitive). -/

    theorem qfoldLe if (𝟙×F(est(R)))qStep ⊑ genStep F(est(R)) then qFold ⊑ genFold F(est(R)) by Rel.Lang.Tm.qfoldLe_den
    theorem estConcat(S : α ⟶ α) if S S ⊑ S then F(est(S)) est(S) ⊑ concat est(S) by Rel.Lang.Tm.estConcat_den
    test x qFold ⊑ x genFold F(est(R))
    test c F(est(R)) est(R) ⊑ c concat est(R)

    /- B&dM p.183 (7.13) on `Vec`: the new square in front of each of the candidates and then the cheapest of them is
       beaten by the cheapest first (`cyl_7_13`); with `zip`, `trans` and `moves` lax natural it is `fusion`. -/

    theorem cons713 if (𝟙×R) ⊑ cons R cons° then (𝟙×est(R))cons ⊑ cp F(cons) est(R) by Rel.Lang.Tm.cons713_den
    test w (𝟙×F(est(R)))Q ⊑ w gen F(est(R))

    /- The laws `fusion` cites besides `cons713` and `estConcat`: `×` and `F` are functors, and `moves`, `trans`, `zip`
       are lax natural (a natural function `η` has `F(S) η ⊑ η G(S)`). -/

    theorem prodComp(A : α ⟶ β, B : β ⟶ γ) : (𝟙×A)(𝟙×B) = (𝟙×(A B)) by Rel.Lang.Tm.prodComp_den
    theorem Fcomp(A : α ⟶ β, B : β ⟶ γ) : F(A)F(B) = F(A B) by Rel.Lang.Tm.Fcomp_den
    theorem movesLax(S : α ⟶ β) : F(S) moves ⊑ moves F(F(S)) by Rel.Lang.Tm.movesLax_den
    theorem transLax(S : α ⟶ β) : F(F(S)) trans ⊑ trans F(P(S)) by Rel.Lang.Tm.transLax_den
    theorem probeL(S : α ⟶ α) : P(est(S)) est(S) ⊑ P(est(S)) est(S) by Rel.Lang.Tm.probeRefl_den




end Rel.Programs
