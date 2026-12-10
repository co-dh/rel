import Rel.Core.Step
import Rel.Programs.Prelude

/-! `∋` is shared by `[A]` and `P(A)` and chosen by type (`doc/set-type.zh.typ` U3 F): the choice is made once the whole
    term is unified (`Pre.setOr`), never by how a chain is grouped. `flat` is `grouped` without the brackets: both
    elaborate, `(𝟙÷∋)E(prefix sum)` fuses to `Λ(prefix sum)` in each, and the two differ only in the bracketing of the
    composition (`flatGrouped`, whose `≜` steps compare denotations up to association). In `seedSet` the step's `P(N)`
    makes the fold seed's `(𝟙÷∋)` the set `∋`: the symmetric division `Pre.symDiv`, which reads `P(N)`'s universe and
    so is refused at run time (write `τ` to run it), where the list `∋` would have made it `Λ(𝟙)` at `[N]`. -/

namespace Rel.Lang.TestSetOrder

open Rel.Programs.prelude in
rel_program setOrd where
    obj N = -10…20
    zero : 1 ⟶ N ≜ {(∗,0)}
    safe : [N] ⟶ [N] ≜ 𝟙 − dom(suffix prefix (𝟙 − dom(sum)))
    flat : [N] ⟶ N ≜ safe (𝟙÷∋)E(prefix sum) elems est(≥)
    grouped : [N] ⟶ N ≜ safe ((𝟙÷∋)E(prefix sum) elems est(≥))
    lean theorem flatGrouped'  : setOrd.flat.rel = setOrd.flat.rel := calc
        (setOrd.flat.rel : _root_.Rel (List Int64) Int64)
        _ = (setOrd.flat.rel : _root_.Rel (List Int64) Int64) := by rel_step [flat] rfl
        _ = (setOrd.flat.rel : _root_.Rel (List Int64) Int64) := by rel_step [grouped] rfl

    D : N ⟶ N ≜ {(-2,-2),(-1,-1),(3,3)}
    A : [N] ⟶ [N] ≜ ran((𝟙÷∋)E(⊤(1,N)D) elems ⦇⊤(1,1)nil, π₁ ∪ (⟨π₁,⊤D⟩snoc)⦈)
    test A flat = A grouped

/-- error: line 36, col 35: R/S reads its operands whole outside a meet with a term run on demand: P(N) has no universe; compose a set of its elements before it (§a) -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program seedSet where
    obj N = -10…20
    zero : 1 ⟶ N ≜ {(∗,0)}
    w : N×(N×B) ⟶ N ≜ (𝟙×π₁)(⊤zero ∪ plus)
    scan : [N] ⟶ P(N) ≜ ⦇zero⟨𝟙,(𝟙÷∋)⟩, ⟨w,(𝟙÷∋)E(w ∪ (π₂π₂∋))⟩⦈ʳπ₂

end Rel.Lang.TestSetOrder
