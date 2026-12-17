import Rel.Lang.Test.Common

namespace Rel.Lang.Test

open Tab Rel.Lang Rel.Alg Rel

/-! The prelude's list `take(n)`, `drop(n)`, `rtake(n)`, `rdrop(n)` (q's `n#x`, `n_x`, `(-n)#x`, `(-n)_x`) on
    `x = [3 1 2]`: the first or last `n`, or all but them; no image when `n > length`. -/
open Rel.Programs.prelude in
rel_program takeDrop where
    obj N = 0…9
    obj K = {a,b}
    x : K ⟶ [N] ≜ {(a, 3 1 2), (b, [1])}
    p1 : 1 ⟶ ℤ ≜ {(∗,1)}
    p2 : 1 ⟶ ℤ ≜ {(∗,2)}
    test x take(p2) = {(a, 3 1)}
    test x rtake(p1) = {(a, [2]), (b, [1])}
    test x rtake(p2) = {(a, 1 2)}
    test x drop(p1) = {(a, 1 2), (b, [])}
    test x rdrop(p1) = {(a, 3 1), (b, [])}
    test x rdrop(p2) = {(a, [3])}
    test x take(p1) at(0) = x cons° π₁
    test x rtake(p1) at(0) = x snoc° π₂
    test x rtake(p1) at(0) = {(a, 2), (b, 1)}
    test x drop(p1) = x cons° π₂
    test x rdrop(p1) = x snoc° π₁
    test x ⟨take(p2), drop(p2)⟩cat ⊑ x
    test x ⟨rdrop(p2), rtake(p2)⟩cat ⊑ x

end Rel.Lang.Test
