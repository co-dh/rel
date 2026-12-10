import Rel.Core.Step
import Rel.Lang.PrefixFold

/-! # `prefix` as a catamorphism

B&dM p.126: `prefix = ⦇nil, nil ∪ cons⦈`, the fold on cons lists whose step, at each element `x` and the prefix
`acc` of the rest, either stops (`nil`) or keeps `x` (`cons`). B&dM's lists are cons lists, so it is the right fold
`⦇…⦈ʳ` here, whose step reads `(x, acc)`. The prelude's `prefix ≜ cat° π₁` is the same relation
(`Rel/Lang/PrefixCata.lean`). -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program prefixCata where
    obj N = 0…9                                   -- the elements

    x : 1 ⟶ [N] ≜ {(∗,3 1 2)}
    e : 1 ⟶ [N] ≜ nil                             -- the empty array

    prefixC : [A] ⟶ [A] ≜ ⦇nil, nil ∪ cons⦈ʳ    -- B&dM p.126 prefix = ⦇nil, nil ∪ cons⦈

    /- B&dM p.126 `⦇nil, nil ∪ cons⦈ʳ = prefix`: `cat° π₁` satisfies the fixed-point equation of the fold, so by the
       fold's universal property it is the fold. -/

    theorem prefixEq : cat° π₁ = nil°nil ∪ (cons°(𝟙×(cat° π₁))(nil ∪ cons)) by Rel.Lang.Tm.prefixEq_den  -- `prefix` satisfies the equation

    lean theorem prefixRow' {«prefixRow#0» : Obj}  : Eq (α := _root_.Rel (List «prefixRow#0».El) (List «prefixRow#0».El)) (@«prefix».rel «prefixRow#0») (Lang.splitDen true «prefixRow#0».El) := calc
        (@«prefix».rel «prefixRow#0» : _root_.Rel (List «prefixRow#0».El) (List «prefixRow#0».El))
        _ = (Lang.splitDen true «prefixRow#0».El : _root_.Rel (List «prefixRow#0».El) (List «prefixRow#0».El)) := by rel_step [«prefix»] rfl

    lean theorem prefixFold' {«prefixFold#0» : Obj}  : Eq (α := _root_.Rel (List «prefixFold#0».El) (List «prefixFold#0».El)) (@prefixC.rel «prefixFold#0») (Lang.splitDen true «prefixFold#0».El) := calc
        (@prefixC.rel «prefixFold#0» : _root_.Rel (List «prefixFold#0».El) (List «prefixFold#0».El))
        _ = (@prefixC.rel «prefixFold#0» : _root_.Rel (List «prefixFold#0».El) (List «prefixFold#0».El)) := by rel_step [prefixC] rfl
        _ = (@«prefix».rel «prefixFold#0» : _root_.Rel (List «prefixFold#0».El) (List «prefixFold#0».El)) := by rel_step [prefixC, «prefix», ran] (foldrUP.rel (B := «prefixFold#0».arr) (A := «prefixFold#0») (@Lang.nilDen Obj.one «prefixFold#0») (@Lang.nilDen («prefixFold#0».prod «prefixFold#0».arr) «prefixFold#0» ⊔ Core.Rel.graph fun p => p.1 :: p.2) (@«prefix».rel «prefixFold#0») (by rel_step [] (prefixEq.rel («prefixEq#0» := «prefixFold#0»))))
        _ = (Lang.splitDen true «prefixFold#0».El : _root_.Rel (List «prefixFold#0».El) (List «prefixFold#0».El)) := by rel_step [] (prefixRow' («prefixRow#0» := «prefixFold#0»))

    check x prefixC = x prefix by Rel.Lang.Tm.prefixFold_input
    test e prefixC = e prefix
    test {(∗,3 1)} ⊑ x prefixC



end Rel.Programs

