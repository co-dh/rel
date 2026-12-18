import Rel.Programs.FrameJoin

/-! `scaleN`, the generator `Bench/FrameScaleT.lean`'s `cumAggPast` pin reads; the ported rows (`frameScaleT3` among
    them, as `TestFrameScale`'s `xM` rows) are in `TestFrameScale.lean`. -/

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

end Rel.Lang.TestFrameScale