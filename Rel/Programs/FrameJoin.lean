import Rel.Programs.FrameGroup

/-! # The dataframe library, part 3: joins and row concatenation (`doc/dataframe-design.zh.typ` §3.2, §3.3): a join
    numbers its matching position pairs with `asc` (lexicographic `(i, j)` order) and reads both frames there. -/

namespace Rel.Programs

open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup in
rel_program frameJoin where
    -- the matching position pairs
    J(a : B ⟶ K, b : D ⟶ K, x : N ⟶ B, y : M ⟶ D) : N ⟶ M ≜ x a (y b)°
    -- `⟨π₁ x, π₂ y⟩`, not `x × y`: the product of the two tables would be built whole before the pairs select from it
    joinOn(K : N ⟶ M, x : N ⟶ B, y : M ⟶ D) : R ⟶ B×D ≜ asc(ran(⟨𝟙, K⟩)) ⟨π₁ x, π₂ y⟩
    innerJoin(a : B ⟶ K, b : D ⟶ K, x : N ⟶ B, y : M ⟶ D) : R ⟶ B×D ≜ joinOn(J(a, b, x, y), x, y)
    -- the inner join on the constant key: `⊤ : ν ⟶ μ` would read the universe of `μ`, which an unbounded `μ` has not
    crossJoin(x : N ⟶ B, y : M ⟶ D) : R ⟶ B×D ≜ innerJoin(⊤ 𝟙(1), ⊤ 𝟙(1), x, y)
    semiJoin(a : B ⟶ K, b : D ⟶ K, x : N ⟶ B, y : M ⟶ D) : N ⟶ B ≜ dom(x) asc(dom(J(a, b, x, y))) x
    antiJoin(a : B ⟶ K, b : D ⟶ K, x : N ⟶ B, y : M ⟶ D) : N ⟶ B ≜ dom(x) asc(dom(x) − dom(J(a, b, x, y))) x
    -- every row of `x` with each match in `y`, or once with the null when it has none
    -- `x × (𝟙 ⊕ y)` as its pair: `×` with a table on the left does not hand its right operand a domain at `N`
    leftJoin(a : B ⟶ K, b : D ⟶ K, x : N ⟶ B, y : M ⟶ D) : R ⟶ B×(1+D) ≜ asc(ran(⟨𝟙, dom(x) tot(J(a, b, x, y))⟩)) ⟨π₁ x, π₂ (𝟙 ⊕ y)⟩
    rightJoin(a : B ⟶ K, b : D ⟶ K, x : N ⟶ B, y : M ⟶ D) : R ⟶ (1+B)×D ≜ leftJoin(b, a, y, x) ⟨π₂, π₁⟩
    -- q's aj, linear: `r` counts `y`'s rows of a key up to a time (`sums` along `τ`, in `μ`), so `m` meets the latest
    -- `u ≤ t`; `agg(m, take({(∗,-1)}) at(0))` is q's tie-break; `dom(x)` before `tot`: its `𝟙 − dom(R)` has no universe at unbounded `ν`
    aj(k : B ⟶ K, t : B ⟶ T, h : D ⟶ K, u : D ⟶ T, x : N ⟶ B, y : M ⟶ D) : N ⟶ B×(1+D) ≜ ⟨x, dom(x) tot(agg(m, take({(∗,-1)}) at(0)) y)⟩ where r ≜ ⟨π₁, sums(counts(ran(x ⟨k, t⟩), (y ⟨h, u⟩)°))⟩, m ≜ x ⟨k, t⟩ r (y ⟨h, u⟩ r)°

    -- `<>`: `y`'s positions shifted past `x`'s, written as `(dom(y) (+n))°` since `(+n)°` reads its whole universe
    append(x : N ⟶ B, y : N ⟶ B) : N ⟶ B ≜ x ∪ ((dom(y) ⟨𝟙, ⊤ count(x)⟩plus)° y)
    -- the left join, then `y`'s rows with no match, null on the left
    fullOuterJoin(a : B ⟶ K, b : D ⟶ K, x : N ⟶ B, y : M ⟶ D) : M ⟶ (1+B)×(1+D) ≜ append(leftJoin(a, b, x, y) ⟨π₁ inr, π₂⟩, antiJoin(b, a, y, x) ⟨⊤ inl, inr⟩)
    unionRows(x : N ⟶ B, y : N ⟶ B) : N ⟶ B ≜ distinct(append(x, y))
    intersect(x : N ⟶ B, y : M ⟶ B) : N ⟶ B ≜ distinct(semiJoin(𝟙, 𝟙, x, y))
    difference(x : N ⟶ B, y : M ⟶ B) : N ⟶ B ≜ distinct(antiJoin(𝟙, 𝟙, x, y))
    symmetricDifference(x : N ⟶ B, y : N ⟶ B) : N ⟶ B ≜ append(difference(x, y), difference(y, x))
    -- pivot long: each row once per value column `a`, `b`, as (id, column name, value); `melt` drops the id
    pivotLong(i : B ⟶ H, s : 1 ⟶ T, a : B ⟶ W, t : 1 ⟶ T, b : B ⟶ W, x : N ⟶ B) : N ⟶ H×(T×W) ≜ append(x ⟨i, ⟨⊤ s, a⟩⟩, x ⟨i, ⟨⊤ t, b⟩⟩)
    melt(s : 1 ⟶ T, a : B ⟶ W, t : 1 ⟶ T, b : B ⟶ W, x : N ⟶ B) : N ⟶ T×W ≜ pivotLong(𝟙, s, a, t, b, x) π₂
    -- pivot wide: one row per key `k` of `x`, in first-occurrence order, its columns `w`; over a finite object `V`
    -- every value is a column, `w = ⟨v ∈ V ↦ pivotCol(k, q, v, f, x)⟩` (doc F1)
    pivotOn(k : B ⟶ K, w : K ⟶ W, x : N ⟶ B) : N ⟶ K×W ≜ firstOcc(x k) x k ⟨𝟙, w⟩
    -- the column of the value `s` of `q`: `f` of the rows with that (key, value), null at a key with none
    pivotCol(k : B ⟶ K, q : B ⟶ T, s : 1 ⟶ T, f : [N] ⟶ D, x : N ⟶ B) : K ⟶ 1+D ≜ ran(x k) tot(⟨𝟙, ⊤ s⟩ agg((x ⟨k, q⟩)°, f))
    pivotWide(k : B ⟶ K, q : B ⟶ T, s : 1 ⟶ T, t : 1 ⟶ T, f : [N] ⟶ D, x : N ⟶ B) : N ⟶ K×((1+D)×(1+D)) ≜ pivotOn(k, ⟨pivotCol(k, q, s, f, x), pivotCol(k, q, t, f, x)⟩, x)
    -- get_dummies' column of the value `s` of `c`: `inr` where a row's `c` is `s` (`c s° s`, the coreflexive `c ≫ (= s)`),
    -- `inl` elsewhere; over a finite object `V`, `⟨v ∈ V ↦ dummy(c, v, x)⟩` is every column (doc F1)
    dummy(c : B ⟶ T, s : 1 ⟶ T, x : N ⟶ B) : N ⟶ 1+1 ≜ dom(x) tot(x c s°)
    -- get_dummies: every column at once, `⟨θ ↦ 1+1⟩` the object with one `1+1` per element of `θ` (F1)
    getDummies(c : B ⟶ T, x : N ⟶ B) : N ⟶ ⟨T ↦ 1+1⟩ ≜ ⟨e ∈ T ↦ dummy(c, e, x)⟩

end Rel.Programs
