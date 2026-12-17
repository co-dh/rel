import Rel.Lang.Test.Common

namespace Rel.Lang.Test

open Tab Rel.Lang Rel.Alg Rel

open Rel.Programs.prelude in
/-- The order of `est front thinL` given as a converse `Q°` against the converse written by hand: a builtin
    (`≤°`, `≥`), a parametrised definition applied then conversed (`R(rating)°`), and a monomorphic one (`R₀°`). -/
rel_program estConv where
    obj E = {a,b,c}
    obj N = 0…20
    rating : E ⟶ N ≜ {(a,3),(b,7),(c,2)}
    H : E ⟶ [E] ≜ {(a,a b),(a,b c),(a,a c),(b,b c),(b,a b)}
    Hn : N ⟶ N ≜ {(1,3),(1,5),(2,4),(2,9)}
    cost(r : A ⟶ B) : [A] ⟶ B ≜ L(r)sum
    R(r : A ⟶ B) : [A] ⟶ [A] ≜ cost(r) ≤ cost(r)°
    Rc(r : A ⟶ B) : [A] ⟶ [A] ≜ cost(r) ≥ cost(r)°
    c₀ : [E] ⟶ N ≜ L(rating)sum
    R₀ : [E] ⟶ [E] ≜ c₀ ≤ c₀°
    R₀c : [E] ⟶ [E] ≜ c₀ ≥ c₀°
    test Λ(Hn)elems est(≤°) = Λ(Hn)elems est(≥)
    test Λ(Hn)elems front(≤°) = Λ(Hn)elems front(≥)
    test Λ(H)elems est(R(rating)°) = Λ(H)elems est(Rc(rating))
    test Λ(H)elems front(R(rating)°) = Λ(H)elems front(Rc(rating))
    test Λ(H)elems est(R₀°) = Λ(H)elems est(R₀c)
    test Λ(H)elems front(R₀°) = Λ(H)elems front(R₀c)
    test Λ(H)elems thinL(R₀°) = Λ(H)elems thinL(R₀c)
    test Λ(H)elems est(R₀) = Λ(H)elems est(R(rating))
    print Λ(Hn)elems est(≤°)
    print Λ(H)elems est(R(rating)°)
    print Λ(H)elems est(R(rating))

-- `R°` picks the greatest cost (`a b`, 10), `R` the least (`a c`, 5)
#guard estConv.prints == [
  "Λ(Hn) elems est(≤°) = {(1, 5), (2, 9)}", "Λ(H) elems est(R(rating)°) = {(a, a b), (b, a b)}",
  "Λ(H) elems est(R(rating)) = {(a, a c), (b, b c)}"]


end Rel.Lang.Test
