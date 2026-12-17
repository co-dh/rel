import Rel.Programs.FrameJoin

/-! `TestFrameScale`'s rows left in the text front end (GEN-M4, blocked): `frameScaleT3` runs the generator on a
    DECLARED object `M = 0…49999` as its positions, which `#rel_compile` does not read (re-probed GEN-G3f):
    `FrameCalc`'s frames are positioned at `long` ("'x : long ⟶ B' given M ⟶ M×M: neither long ⟶ B nor a family
    I ⟶ long×B"), and with the positions at `long` the filter `below` reads `⊤` on no domain ("a leaf on demand ran
    with its domain unknown"). `scaleN` is the generator `Bench/FrameScaleT.lean`'s `cumAggPast` pin reads. The
    ported rows are in `TestFrameScale.lean`. -/

namespace Rel.Lang.TestFrameScale

-- The same pipeline at the unbounded `N`: the positions
-- `0…n−1` as decimal digit strings, `⟨P, D⟩` pairing each number of `P` with each digit `d` into `10p + d`.
-- At `N` no row reads a universe, so `n = 10⁵` runs where `M` stops below 10⁴; this module builds in 7.5 s with the
-- three joins, 6.4 s without (measured).
open Rel.Programs.prelude in
rel_program scaleN where
    obj N
    D : 1 ⟶ N ≜ {(∗,0),(∗,1),(∗,2),(∗,3),(∗,4),(∗,5),(∗,6),(∗,7),(∗,8),(∗,9)}
    d2 : 1 ⟶ N ≜ ⟨D, D⟩ ⟨⟨π₁, ⊤ {(∗,10)}⟩times, π₂⟩plus
    d3 : 1 ⟶ N ≜ ⟨d2, D⟩ ⟨⟨π₁, ⊤ {(∗,10)}⟩times, π₂⟩plus
    k50 : N ⟶ N ≜ ran(⟨{(∗,0),(∗,1),(∗,2),(∗,3),(∗,4)}, D⟩ ⟨⟨π₁, ⊤ {(∗,10)}⟩times, π₂⟩plus)
    y : N ⟶ N×N ≜ ran(d2) ⟨𝟙, succ⟩

-- The generator on a DECLARED object: `n = 10³`, `T = 10`, `M` holding the largest sum 49T + 50T(T−1) = 4990 and
-- 1275T = 12750; `Bench/FrameScale.lean` runs it at 10⁴ rows on 0…499999
open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup Rel.Programs.frameJoin in
rel_program frameScaleT3 where
    obj M = 0…49999
    -- `i < b` as `i div b = 0`: `dom(< b̂°)` reads `<` on M×M, |M|² pairs
    below(b : 1 ⟶ M) : M ⟶ M ≜ dom(⟨𝟙, ⊤ b⟩div {(0,0)})
    x : M ⟶ M×M ≜ below({(∗,1000)}) ⟨⟨𝟙, ⊤ {(∗,100)}⟩mod, 𝟙⟩
    y : M ⟶ M×M ≜ below({(∗,100)}) ⟨𝟙, succ⟩
    xf : M ⟶ M×M ≜ filterBy(dom(π₁ below({(∗,50)})), x)
    test count(xf) = {(∗,500)}
    -- group `j` is key `j`: `(j, 10j + 4500)`
    test aggregate(π₁, L(xf π₂) sum, xf) = below({(∗,50)}) ⟨𝟙, ⟨𝟙, ⊤ {(∗,10)}⟩times ⟨𝟙, ⊤ {(∗,4500)}⟩plus⟩
    j : M ⟶ (M×M)×(M×M) ≜ innerJoin(π₁, π₁, xf, y)
    test count(j) = {(∗,500)}
    test summarize(L(j π₂ π₂) sum, j) = {(∗,12750)}



end Rel.Lang.TestFrameScale