import Rel.Programs.Prelude

/-! # The dataframe library, part 1 (`doc/dataframe-design.zh.typ` §2, §3.1): a frame is `x : ν ⟶ β`, positions to
    rows, and a verb whose result is a new frame is a position map `ι` followed by `x`. Every definition is generic
    in the position object `ν`; a new frame's positions are numbered by the row `asc` (one sort). -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program frame where
    -- aggregation: `f` reads the image of `R` as an array of positions, ascending (Λ's order)
    agg(R : A ⟶ N, f : [N] ⟶ D) : A ⟶ D ≜ dom(R) Λ(R) elems f
    -- `(dom(x) ⊤)°`, not `⊤ dom(x)`: at an unbounded `ν` the leaf `⊤ : 1 ⟶ ν` has no domain to run on
    summarize(f : [N] ⟶ D, x : N ⟶ B) : 1 ⟶ D ≜ agg((dom(x) ⊤)°, f)
    count(x : N ⟶ B) : 1 ⟶ N ≜ summarize(length, x)
    over(a : B ⟶ C, f : [N] ⟶ D, x : N ⟶ B) : N ⟶ B×D ≜ ⟨x, x a agg((x a)°, f)⟩

    -- row windows, q's `n#x` and `n_x`: `n : 1 ⟶ ℤ` is a signed count, as `−n` is no element of a bounded `ν`. `(<n)`
    -- keeps `hi` and `Drop` moves `x`'s own positions down by `n` (`(+n)` has no domain at an unbounded `ν`, and below 0
    -- is a position there), each gated by the sign of `n`; for `n < 0` the last `−n` rows are `Take`'s, renumbered by
    -- `asc`, and the others `Drop`'s, `count + n` being negative when `−n` exceeds the rows
    pos(n : 1 ⟶ ℤ) : 1 ⟶ N ≜ n $ N
    cut(n : 1 ⟶ ℤ, x : N ⟶ B) : 1 ⟶ ℤ ≜ ⟨count(x) $ ℤ, n⟩plus
    Take(n : 1 ⟶ ℤ, x : N ⟶ B) : N ⟶ B ≜ (dom(dom(x) ⊤ dom(n ≥ {(∗,0)}°)) dom(< pos(n)°) x) ∪ (dom(dom(x) ⊤ dom(n < {(∗,0)}°)) dom(x) asc(dom(dom(x) $ ℤ dom(≥ cut(n, x)°))) x)
    Drop(n : 1 ⟶ ℤ, x : N ⟶ B) : N ⟶ B ≜ (dom(dom(x) ⊤ dom(n ≥ {(∗,0)}°)) (dom(x) dom(≥ pos(n)°) ⟨𝟙, ⊤ pos(n)⟩minus)° x) ∪ (dom(dom(x) ⊤ dom(n < {(∗,0)}°)) dom(dom(x) $ ℤ dom(< cut(n, x)°)) x)
    range(a : 1 ⟶ ℤ, b : 1 ⟶ ℤ, x : N ⟶ B) : N ⟶ B ≜ Take(⟨b, a⟩minus, Drop(a, x))
    -- `dom(x)` before `asc`: a kept row's new position is one of `x`'s, the demand `asc` needs at an unbounded `ν`
    filterBy(p : B ⟶ B, x : N ⟶ B) : N ⟶ B ≜ dom(x) asc(pull(x, p)) x
    -- rolling window: `i = j + d`, `d < w`, written from the `j` side so no position below 0 is formed; the offsets
    -- `d` are `x`'s own positions below `w`, so m·w pairs are built, not the m²/2 of `≥ ∩ (j + w > i)`
    win(w : 1 ⟶ N, x : N ⟶ B) : N ⟶ N ≜ (dom(x) ⟨𝟙, ⊤ (dom(x) < w°)°⟩plus dom(x))°
    rolling(w : 1 ⟶ N, f : [N] ⟶ D, x : N ⟶ B) : N ⟶ D ≜ agg(win(w, x), f)
    -- cumulative aggregate (polars cum_sum, q's sums with `f` = sum): row `i` folds rows `j ≤ i`; m²/2 pairs
    cumAgg(f : [N] ⟶ D, x : N ⟶ B) : N ⟶ D ≜ agg(dom(x) ≥ dom(x), f)
    -- q's `sums` within each group `g` (polars cum_sum().over(g)), linear: the row `sums` scans `(g(i), i)` in order
    sumsBy(g : N ⟶ K, c : N ⟶ C) : N ⟶ C ≜ ⟨g, 𝟙⟩ sums(⟨g, 𝟙⟩° c)
    -- `cumAgg(F(c) sum, c)` in m rows, not m²/2: one group
    cumSum(c : N ⟶ C) : N ⟶ C ≜ sumsBy(dom(c) ⊤ 𝟙(1), c)
    -- at each point of `D` the length of `R`'s image, 0 where it has none: a count lives in `R`'s position object `ν`,
    -- which `length` gives it, so a generic body's count needs no numeral put at an object variable
    counts(D : A ⟶ A, R : A ⟶ N) : A ⟶ N ≜ agg(R, length) ∪ ((D − dom(R)) ⊤ {(∗,0)})

    -- columns: `tot(R)` makes a partial column total, null where `R` has no value
    tot(R : A ⟶ B) : A ⟶ 1+B ≜ R inr ∪ ((𝟙 − dom(R)) ⊤ inl)
    -- the rows whose nullable column `c` holds a value, or holds the null
    filterJust(c : B ⟶ 1+C, x : N ⟶ B) : N ⟶ B ≜ filterBy(dom(c inr°), x)
    filterNothing(c : B ⟶ 1+C, x : N ⟶ B) : N ⟶ B ≜ filterBy(dom(c inl°), x)
    -- q's xprev: row `i` reads row `i − n`, null where there is none; `diff` subtracts it from row `i`
    shift(n : 1 ⟶ N, x : N ⟶ B) : N ⟶ 1+B ≜ dom(x) tot(⟨𝟙, ⊤ n⟩minus x)
    diff(n : 1 ⟶ N, x : N ⟶ C) : N ⟶ 1+C ≜ dom(x) tot(⟨x, ⟨𝟙, ⊤ n⟩minus x⟩minus)
    -- q's next, `n` rows ahead (polars shift(−n), q's `(−n) xprev`): `plus`, as `−n` is no element of a bounded `ν`
    next(n : 1 ⟶ N, x : N ⟶ B) : N ⟶ 1+B ≜ dom(x) tot(⟨𝟙, ⊤ n⟩plus x)
    -- the first and last row, null on an empty frame (`at(0)` of the ascending positions is the first)
    firstOrNothing(x : N ⟶ B) : 1 ⟶ 1+B ≜ tot(summarize(at(0), x) x)
    lastOrNothing(x : N ⟶ B) : 1 ⟶ 1+B ≜ tot(summarize(take({(∗,-1)}) at(0), x) x)
    -- the null rows of the nullable column `c`
    nulls(c : B ⟶ 1+C, x : N ⟶ B) : 1 ⟶ N ≜ count(filterNothing(c, x))
    -- q's fills: `r(i)` counts the valued rows `j ≤ i`, so `p` sends `i` to the valued row of equal count, the last
    -- one `≤ i`; at count 0 there is none and the null stays
    fills(c : N ⟶ 1+C) : N ⟶ 1+C ≜ (p ∪ (dom(c) − dom(p))) c where r ≜ cumSum(counts(dom(c), dom(c inr°))), p ≜ r (dom(c inr°) r)°
    -- `|||` (polars hstack, q's `,'`): the rows side by side, none unless both frames have the same length
    hstack(x : N ⟶ B, y : N ⟶ D) : N ⟶ B×D ≜ dom(⟨x, y⟩ ⊤ count(x) count(y)°) ⟨x, y⟩
    applyWhere(p : B ⟶ B, e : B ⟶ B) : B ⟶ B ≜ (p e) ∪ (𝟙 − p)
    -- DataHaskell's function lifts (F7): the element function `f` is a Rel definition passed as a relation, never a
    -- host function, which would be a kernel outside the primitives; a partial `f` leaves its rows without an image
    lift(f : C ⟶ D, c : B ⟶ C) : B ⟶ D ≜ c f
    lift2(f : C×D ⟶ E, a : B ⟶ C, b : B ⟶ D) : B ⟶ E ≜ ⟨a, b⟩ f
    -- the frame form: column `a` replaced by `f` of it, in front of the columns `b` kept
    apply(f : C ⟶ E, a : B ⟶ C, b : B ⟶ D, x : N ⟶ B) : N ⟶ E×D ≜ x ⟨lift(f, a), b⟩
    -- on `1+X` the null passes: `bind`'s `f` may itself give the null, `nullLift`'s gives a value; `nullLift2` is
    -- the null where either column is
    bind(f : C ⟶ 1+D, c : B ⟶ 1+C) : B ⟶ 1+D ≜ c [inl, f]
    nullLift(f : C ⟶ D, c : B ⟶ 1+C) : B ⟶ 1+D ≜ bind(f inr, c)
    nullLift2(f : C×D ⟶ E, a : B ⟶ 1+C, b : B ⟶ 1+D) : B ⟶ 1+E ≜ (lift2(f, a inr°, b inr°) inr) ∪ ((dom(⟨a, b⟩) − dom(⟨a inr°, b inr°⟩)) ⊤ inl)
    contains(s : [A] ⟶ [A]) : [A] ⟶ [A] ≜ dom(suffix prefix s)
    -- q's `vs` at the separator `s` (a coreflexive, as `contains` takes it): a left fold appends each element to the
    -- last piece and cuts that piece where it ends in `s`; a fold, not `where` of the matches, because q keeps the
    -- leftmost non-overlapping ones, which only a left-to-right scan can pick (`"aba"` in `"ababa"` once)
    splitOn(s : [A] ⟶ [A]) : [A] ⟶ [[A]] ≜ ⦇nil τ elems, a (e ∪ ((𝟙 − dom(e)) snoc))⦈ where a ≜ ⟨π₁ drop({(∗,-1)}), ⟨π₁ take({(∗,-1)}) at(0), π₂⟩snoc⟩, e ≜ (𝟙 × (cat° (𝟙 × s))) ⟨⟨π₁, π₂ π₁⟩snoc, nil⟩snoc
    -- a regex as its automaton, the cells some run from the start `q` ends in an accepting state of `A`: the fold's
    -- step is the transition relation `T` (a relation, so `T` may be an NFA); compiling a regex to `T` is outside
    match(T : S×B ⟶ S, q : 1 ⟶ S, A : S ⟶ S) : [B] ⟶ [B] ≜ dom(⦇q, T⦈ A)
    -- each cell to each of its contiguous pieces (`suffix prefix`, as `contains` forms them) that `match` accepts
    matchAll(T : S×B ⟶ S, q : 1 ⟶ S, A : S ⟶ S) : [B] ⟶ [B] ≜ suffix prefix match(T, q, A)

end Rel.Programs
