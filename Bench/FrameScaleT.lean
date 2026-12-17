import Rel.Lang.TestFrameScaleT

/-! `FrameScale`'s rows left in the text front end (GEN-M4): `frameScaleT` is blocked as `TestFrameScaleT`'s
    `frameScaleT3` (a declared object `M`); `cumAggPast` pins the old checker's cross-bound message, a front-end
    test listed for GEN-G2. `scale5` is the 10⁵-row frame it reads (`FrameScale.lean` holds the ported rows). -/

namespace Rel.Lang.TestFrameScale

open Rel.Programs.prelude Rel.Programs.frame Rel.Programs.frameGroup Rel.Programs.frameJoin in
rel_program frameScaleT where
    -- one object for positions, keys and values, holding the largest sum: 49T + 50T(T−1) = 499900, 1275T = 127500
    obj M = 0…499999
    -- `i < b` as `i div b = 0`: `dom(< b̂°)` reads `<` on M×M, |M|² pairs
    below(b : 1 ⟶ M) : M ⟶ M ≜ dom(⟨𝟙, ⊤ b⟩div {(0,0)})
    x : M ⟶ M×M ≜ below({(∗,10000)}) ⟨⟨𝟙, ⊤ {(∗,100)}⟩mod, 𝟙⟩
    y : M ⟶ M×M ≜ below({(∗,100)}) ⟨𝟙, succ⟩
    xf : M ⟶ M×M ≜ filterBy(pull(π₁, below({(∗,50)})), x)
    test count(xf) = {(∗,5000)}
    -- group `j` is key `j` (keys 0…49 first occur at positions 0…49): `(j, 100j + 495000)`
    test aggregate(π₁, L(xf π₂) sum, xf) = below({(∗,50)}) ⟨𝟙, ⟨𝟙, ⊤ {(∗,100)}⟩times ⟨𝟙, ⊤ {(∗,495000)}⟩plus⟩
    j : M ⟶ (M×M)×(M×M) ≜ innerJoin(π₁, π₁, xf, y)
    test count(j) = {(∗,5000)}
    test summarize(L(j π₂ π₂) sum, j) = {(∗,127500)}

open Rel.Programs.prelude scaleN in
rel_program scale5 where
    d4 : 1 ⟶ N ≜ ⟨d3, D⟩ ⟨⟨π₁, ⊤ {(∗,10)}⟩times, π₂⟩plus
    d5 : 1 ⟶ N ≜ ⟨d4, D⟩ ⟨⟨π₁, ⊤ {(∗,10)}⟩times, π₂⟩plus
    x : N ⟶ N×N ≜ ran(d5) ⟨⟨𝟙, ⊤ {(∗,100)}⟩mod, 𝟙⟩


-- `cumAgg` reads `dom(x) ≥ dom(x)`, 10¹⁰ pairs at 10⁵ rows: the message is the cross bound's, which `GenK.comp`
-- once dropped for the one of the order it tried second ("a leaf on demand ran with its domain unknown")
/-- error: rel_program Rel.Lang.TestFrameScale.cumAggPast: line 39, col 5: check cumAgg(L(x π₂) sum, x), x π₂: cross: 100000 values of the left object by 100000 of the right is 10000000000 pairs, past the bound 268435456: a relation on two whole objects (`≤`, `<`, `⊤`) read where nothing bounds it to fewer pairs; meet it with a table (`T ∩ ≤` tests T's pairs only) or compose a smaller table on each side (`K ≤ L`); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
cumAgg(L(x π₂) sum, x): cross: 100000 values of the left object by 100000 of the right is 10000000000 pairs, past the bound 268435456: a relation on two whole objects (`≤`, `<`, `⊤`) read where nothing bounds it to fewer pairs; meet it with a table (`T ∩ ≤` tests T's pairs only) or compose a smaller table on each side (`K ≤ L`); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown -/
#guard_msgs in
open Rel.Programs.prelude Rel.Programs.frame scaleN scale5 in
rel_program cumAggPast where
    test cumAgg(L(x π₂) sum, x) = x π₂


end Rel.Lang.TestFrameScale