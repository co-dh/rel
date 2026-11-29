import Rel.Lang.Test.Common

namespace Rel.Lang.Test

open Tab Rel.Lang Rel.Alg Rel

/-! The prelude's list `take(n)` and `drop(n)` (q's `n#x`, `n_x`) on `x = [3 1 2]`: the first `n`, or for `n < 0` the last
    `−n`; no image when `|n| > length`. `Z` holds the negative literal, `p2` and `m1` are `2` and `−1`. -/
open Rel.Programs.prelude in
rel_program takeDrop where
    obj N = 0…9
    obj Z
    obj K = {a,b}
    x : K ⟶ [N] ≜ {(a, 3 1 2), (b, [1])}
    m1 : 1 ⟶ Z ≜ {(∗,-1)}
    p1 : 1 ⟶ Z ≜ {(∗,1)}
    p2 : 1 ⟶ Z ≜ {(∗,2)}
    test x take(p2) = {(a, 3 1)}
    test x take(m1) = {(a, [2]), (b, [1])}
    test x drop(p1) = {(a, 1 2), (b, [])}
    test x drop(m1) = {(a, 3 1), (b, [])}
    test x take(p1) at(0) = x head
    test x take(m1) at(0) = x last
    test x take(m1) at(0) = {(a, 2), (b, 1)}
    test x drop(p1) = x tail
    test x drop(m1) = x init
    test x ⟨take(p2), drop(p2)⟩cat ⊑ x

end Rel.Lang.Test
