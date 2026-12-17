import Rel.Programs.Frame

/-! # The dataframe library, part 2: sorting and grouping (`doc/dataframe-design.zh.typ` §3.1, rewritten forms of
    `/data/tmp/dfplan/plan.md` §a). A column `c : ν ⟶ γ` is the frame composed with a field (`x a`); a group is
    numbered by the first occurrence of its key, in position order. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.frame in
rel_program frameGroup where
    -- q's idesc, stable: `asc` on (value, m−1−i) read from its end, so `r : i ↦ m−1−i` on both sides
    idesc(c : N ⟶ C) : N ⟶ N ≜ r asc(ran(⟨c, r⟩)) π₂ r where r ≜ dom(c) ⟨⊤ count(c), succ⟩minus
    sortBy(a : B ⟶ C, x : N ⟶ B) : N ⟶ B ≜ dom(x) iasc(x a) x
    topBy(n : 1 ⟶ ℤ, a : B ⟶ C, x : N ⟶ B) : N ⟶ B ≜ Take(n, sortBy(a, x))
    sortByDesc(a : B ⟶ C, x : N ⟶ B) : N ⟶ B ≜ dom(x) idesc(x a) x
    -- the `n` rows of largest `a`, ties in position order (`bottomK` is `topBy`)
    topK(n : 1 ⟶ ℤ, a : B ⟶ C, x : N ⟶ B) : N ⟶ B ≜ Take(n, sortByDesc(a, x))

    -- `at(0)` of the ascending image is the first position of each key: no self-join
    firstOcc(c : N ⟶ C) : N ⟶ N ≜ dom(c) asc(ran(agg(c°, at(0))))
    -- q's group as a relation: group number ↦ the positions holding its key, given the first occurrences `p`
    groupOn(p : N ⟶ N, c : N ⟶ C) : N ⟶ N ≜ p c c°
    group(c : N ⟶ C) : N ⟶ N ≜ groupOn(firstOcc(c), c)
    lastOcc(c : N ⟶ C) : N ⟶ N ≜ agg(group(c), last)
    distinct(x : N ⟶ B) : N ⟶ B ≜ firstOcc(x) x
    -- q's `last v by c` and `sum v by c`: `aggregateCol` with `p c` as `distinct(c)`
    lastBy(c : N ⟶ C, v : N ⟶ D) : N ⟶ C×D ≜ ⟨distinct(c), agg(distinct(c) c°, last v)⟩
    sumBy(c : N ⟶ C, v : N ⟶ D) : N ⟶ C×D ≜ ⟨distinct(c), agg(distinct(c) c°, L(v) sum)⟩
    -- q's `group c`: each group's key beside its positions, a cell `aggregateCol`'s `f` reads as it is
    groups(c : N ⟶ C) : N ⟶ C×[N] ≜ ⟨distinct(c), agg(distinct(c) c°, 𝟙)⟩

    -- the key column and its first occurrences are call arguments, so each is computed once (a table) and read by
    -- both the keys and the groups: a call body sees only its parameters, so nothing else shares an open subterm
    aggregateOn(p : N ⟶ N, c : N ⟶ C, f : [N] ⟶ D) : N ⟶ C×D ≜ ⟨p c, agg(groupOn(p, c), f)⟩
    aggregateCol(c : N ⟶ C, f : [N] ⟶ D) : N ⟶ C×D ≜ groups(c) ⟨π₁, π₂ f⟩
    aggregate(a : B ⟶ C, f : [N] ⟶ D, x : N ⟶ B) : N ⟶ C×D ≜ aggregateCol(x a, f)
    collect(a : B ⟶ C, c : B ⟶ D, x : N ⟶ B) : N ⟶ C×[D] ≜ aggregate(a, L(x c), x)
    valueCounts(a : B ⟶ C, x : N ⟶ B) : N ⟶ C×N ≜ aggregate(a, length, x)
    countDistinct(x : N ⟶ B) : 1 ⟶ N ≜ count(distinct(x))
    -- the most frequent value; among ties the first to occur (`idesc` is stable)
    mode(a : B ⟶ C, x : N ⟶ B) : 1 ⟶ C ≜ summarize(at(0), s) s where s ≜ idesc(valueCounts(a, x) π₂) valueCounts(a, x) π₁

/-! Real-valued statistics (q's names), never an integer quotient, each generic over the float object `φ` its result
    lives in, which the expected type at each use fixes: values are cast to `φ` before they are summed or multiplied,
    so integer and float columns both work. A number verb (`plus`, `minus`, `times`, `%`, `sqrt`) gives its operands
    no expected type, so a statistic called as an operand is written `stat 𝟙(φ)`: its own `φ` is fixed by nothing else. `Z` is the object a day count lives in. A program of
    its own: its objects take part in reading every literal of a program that opens it. -/
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup in
rel_program frameStat where
    obj Z : i64
    -- on the array of a column's values, like prim `sum`: `summarize(F(c) avg, c)` for a column,
    -- `aggregate(a, F(x c) avg, x)` per group. Values are cast to `φ` once, here and in `cov`: a sum or product in
    -- the column's own object would leave it (a bounded one) or be an integer (q's `avg` of longs is a float)
    avg : [C] ⟶ F ≜ L(𝟙 $ F) ⟨sum, length $ F⟩%
    -- `var` and `svar` are `cov`, `scov` of a column with itself; `scov` scales by n/(n−1), none at one row
    cov : [C×C] ⟶ G ≜ L(⟨π₁ $ G, π₂ $ G⟩) ⟨L(times 𝟙(G)) avg 𝟙(G), ⟨L(π₁) avg 𝟙(G), L(π₂) avg 𝟙(G)⟩times⟩minus
    scov : [C×C] ⟶ F ≜ ⟨cov 𝟙(F), ⟨length $ F, drop({(∗,1)}) length $ F⟩%⟩times
    var : [C] ⟶ F ≜ L(⟨𝟙, 𝟙⟩) cov
    svar : [C] ⟶ F ≜ L(⟨𝟙, 𝟙⟩) scov
    dev : [C] ⟶ F ≜ var 𝟙(F) sqrt
    sdev : [C] ⟶ F ≜ svar 𝟙(F) sqrt
    -- q calls it `cor`; named `corr` because the prelude's `cor` is already the coreflexive of a relation's pairs
    corr : [C×C] ⟶ G ≜ ⟨cov 𝟙(G), ⟨L(π₁) dev 𝟙(G), L(π₂) dev 𝟙(G)⟩times⟩%
    -- skewness, population (DataHaskell's `skewness'`, g1 = m3/m2^1.5): m3 = E[x³] − 3μσ² − μ³ over σ²·σ; each value
    -- is cast to `φ` before it is cubed, never a cube in γ
    skewness : [C] ⟶ F ≜ ⟨⟨L(𝟙 $ F ⟨⟨𝟙, 𝟙⟩times, 𝟙⟩times 𝟙(F)) avg 𝟙(F), ⟨avg 𝟙(F), ⟨⟨var 𝟙(F), ⟨var 𝟙(F), var 𝟙(F)⟩plus⟩plus, ⟨avg 𝟙(F), avg 𝟙(F)⟩times⟩plus⟩times⟩minus, ⟨var 𝟙(F), dev 𝟙(F)⟩times⟩%
    -- the position h = p·(n−1) on `c` sorted (DataHaskell's `quantiles'` and `quantilesOrd'`), none unless 0 ≤ p ≤ 1
    quantilePos(p : 1 ⟶ F, c : N ⟶ C) : 1 ⟶ F ≜ dom(⟨lo, p⟩ cor(≤)) dom(⟨p, hi⟩ cor(≤)) ⟨p, ⟨count(c) $ F, hi⟩minus⟩times where hi ≜ {(∗,1.0)}, lo ≜ {(∗,0.0)}
    -- linear interpolation (DataHaskell `quantiles'`, polars "linear"): at h on `c` sorted, the rows `i` with
    -- |i − h| < 1 weighted 1 − |i − h|, i.e. lower + frac·(upper − lower); q's `med` is p = 0.5
    quantile(p : 1 ⟶ G, c : N ⟶ C) : 1 ⟶ G ≜ summarize(L(q) sum, q) where hi ≜ {(∗,1.0)}, lo ≜ {(∗,0.0)}, d ≜ ⟨dom(c) $ G, ⊤ quantilePos(p, c)⟩minus, w ≜ ⟨⊤ hi, ⟨d, ⟨⊤ lo, d⟩minus⟩max⟩minus, q ≜ dom(⟨⊤ lo, w⟩ cor(<)) ⟨w, sortBy(𝟙, c) $ G⟩times
    -- no interpolation, so any ordered `γ` (DataHaskell `genericPercentile`): the sorted row at position ⌊h⌋, the
    -- position read as an integer `Z` and matched against each row's own position cast to `Z`
    genericPercentile(p : 1 ⟶ F, c : N ⟶ C) : 1 ⟶ C ≜ quantilePos(p, c) floor 𝟙(Z) (dom(c) $ Z)° sortBy(𝟙, c)
    -- per row (x − mean)/std, the sample std as DataHaskell's `variance'` (n − 1); none at one row
    zScore(c : N ⟶ C) : N ⟶ G ≜ ⟨⟨c $ G, ⊤ m⟩minus, ⊤ s⟩% where m ≜ summarize(L(c) avg 𝟙(G), c), s ≜ summarize(L(c) sdev 𝟙(G), c)
    valueProportions(a : B ⟶ C, x : N ⟶ B) : N ⟶ C×F ≜ valueCounts(a, x) ⟨π₁, ⟨π₂ $ F, ⊤ count(x) $ F⟩%⟩
    -- count, mean, std (pandas: the sample one, null at one row), min, max of a column
    describe(c : N ⟶ C) : 1 ⟶ N×(G×((1+G)×(C×C))) ≜ ⟨count(c), ⟨summarize(L(c) avg, c), ⟨tot(summarize(L(c) sdev, c)), ⟨summarize(L(c) Λ(∋) elems at(0), c), summarize(L(c) Λ(∋) elems last, c)⟩⟩⟩⟩
    -- the days from `b` to `a`, at any date object `δ`: each date read as its day count
    daysBetween(a : N ⟶ D, b : N ⟶ D) : N ⟶ Z ≜ ⟨a $ Z, b $ Z⟩minus

/-! The random source (`doc/dataframe-design.zh.typ` F8): `rand(s, x)` is splitmix64 (`mix`, `Op.mixWord`) at the
    counter `i + s` of each position `i`, a pure hash, so every definition here is a relation that answers the same
    for the same seed `s`. `R` holds the draws, `[0, 2^63)`; `Q` the fraction `p` of `randomSplit`. -/
open Rel.Programs.prelude Rel.Programs.frame in
rel_program frameRand where
    obj R : i64
    obj Q : f64
    -- the seeded stream (numpy `default_rng(s)`, as a relation, not a stateful object): position `i` to the draw
    -- `mix(i + s)`; it has no domain of its own, so a reader bounds it (`rand`, `Take(n, mkRandom(s))`)
    mkRandom(s : 1 ⟶ R) : N ⟶ R ≜ ⟨𝟙 $ R, ⊤ s⟩plus mix
    rand(s : 1 ⟶ R, x : N ⟶ B) : N ⟶ R ≜ dom(x) mkRandom(s)
    -- the rows in the order of their draws (`iasc` is stable, so equal draws keep position order)
    shuffle(s : 1 ⟶ R, x : N ⟶ B) : N ⟶ B ≜ dom(x) iasc(rand(s, x)) x
    sample(s : 1 ⟶ R, n : 1 ⟶ ℤ, x : N ⟶ B) : N ⟶ B ≜ Take(n, shuffle(s, x))
    -- `sample` within each group of `x a` (pandas `groupby(a).sample(n)`): in `shuffle`'s order, the rows whose
    -- count within their group (`sumsBy` of ones, from 1) is at most `n`; one group is `sample`
    stratifiedSample(s : 1 ⟶ R, n : 1 ⟶ N, a : B ⟶ C, x : N ⟶ B) : N ⟶ B ≜ dom(y) asc(dom(⟨sumsBy(y a, dom(y) ⊤ one), ⊤ n $ R⟩ cor(≤))) y where y ≜ shuffle(s, x), one ≜ {(∗,1)}
    -- the rows whose draw is below `p·2^63`, read as `draw div 2^10 < p·2^53` so the draw is an exact `f64`;
    -- `randomRest` is the other rows, so the two split `x`
    randomSplit(s : 1 ⟶ R, p : 1 ⟶ Q, x : N ⟶ B) : N ⟶ B ≜ dom(⟨⟨rand(s, x), ⊤ k⟩div $ Q, ⊤ ⟨p, m⟩times⟩ cor(<)) x where k ≜ {(∗,1024)}, m ≜ {(∗,9007199254740992.0)}
    randomRest(s : 1 ⟶ R, p : 1 ⟶ Q, x : N ⟶ B) : N ⟶ B ≜ (dom(x) − dom(randomSplit(s, p, x))) x
    -- the fold of each row, `0 … k − 1`
    kFolds(s : 1 ⟶ R, k : 1 ⟶ R, x : N ⟶ B) : N ⟶ R ≜ ⟨rand(s, x), ⊤ k⟩mod

end Rel.Programs
