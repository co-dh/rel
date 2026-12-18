import Rel.Lang.TestFrameScaleT

/-! `FrameScale`'s rows left in the text front end (GEN-M4): `cumAggPast` pins the old checker's cross-bound message,
    a front-end test listed for GEN-G2; `scale5` is the 10⁵-row frame it reads (`FrameScale.lean` holds the ported
    rows, `frameScaleT` among them as `xM5`). -/

namespace Rel.Lang.TestFrameScale

open Rel.Programs.prelude scaleN in
rel_program scale5 where
    d4 : 1 ⟶ N ≜ ⟨d3, D⟩ ⟨⟨π₁, ⊤ {(∗,10)}⟩times, π₂⟩plus
    d5 : 1 ⟶ N ≜ ⟨d4, D⟩ ⟨⟨π₁, ⊤ {(∗,10)}⟩times, π₂⟩plus
    x : N ⟶ N×N ≜ ran(d5) ⟨⟨𝟙, ⊤ {(∗,100)}⟩mod, 𝟙⟩


-- `cumAgg` reads `dom(x) ≥ dom(x)`, 10¹⁰ pairs at 10⁵ rows: the message is the cross bound's, which `GenK.comp`
-- once dropped for the one of the order it tried second ("a leaf on demand ran with its domain unknown")
/-- error: rel_program Rel.Lang.TestFrameScale.cumAggPast: line 23, col 5: check cumAgg(L(x π₂) sum, x), x π₂: cross: 100000 values of the left object by 100000 of the right is 10000000000 pairs, past the bound 268435456: a relation on two whole objects (`≤`, `<`, `⊤`) read where nothing bounds it to fewer pairs; meet it with a table (`T ∩ ≤` tests T's pairs only) or compose a smaller table on each side (`K ≤ L`); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown
cumAgg(L(x π₂) sum, x): cross: 100000 values of the left object by 100000 of the right is 10000000000 pairs, past the bound 268435456: a relation on two whole objects (`≤`, `<`, `⊤`) read where nothing bounds it to fewer pairs; meet it with a table (`T ∩ ≤` tests T's pairs only) or compose a smaller table on each side (`K ≤ L`); run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown; run the other operand first: a leaf on demand ran with its domain unknown -/
#guard_msgs in
open Rel.Programs.prelude Rel.Programs.frame scaleN scale5 in
rel_program cumAggPast where
    test cumAgg(L(x π₂) sum, x) = x π₂


end Rel.Lang.TestFrameScale