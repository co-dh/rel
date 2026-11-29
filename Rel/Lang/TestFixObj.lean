import Rel.Programs.Prelude

/-! FIXF-8a: a parametric object `obj G(X) = 1 + X×A×X` is a `PF` with numbered positions. `G(B)` is an object,
    `G(R)` its relator (`PF.map`), `fix(G)` the initial algebra (`Obj.fix`); `fix` of a position under `[ ]` is
    refused naming the position. LF-6: `fix(G)` of a chain (every row at most one `X`) with a payload is the list
    `[A]`: refused. -/

namespace Rel.Lang.TestFixObj

-- `inr` is natural for `G(r)`: `inr G(r) = (r×𝟙×r) inr`, the `X×A×X` summand of `PF.map` (`inl° 𝟙 inl ∪ inr° ⟨π₁r, π₂⟩ inr`)
open Rel.Programs.prelude in
rel_program fixObj where
    obj N = 0…2
    obj A = {a1,a2}
    obj G(X) = 1 + (X×A×X)
    obj T = fix(G)
    r : N ⟶ N ≜ {(0,1),(0,2)}
    t : T ⟶ T ≜ 𝟙
    test inr G(r) = (r × 𝟙 × r) inr

/-- error: line 25, col 21: fix(H): the position X is under [ ], a composite with the list functor T, which is no PF node; the position must be bare -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixObjList where
    obj H(X) = 1 + [X]
    obj U = fix(H)
    idU : U ⟶ U ≜ 𝟙

-- LF-6: a chain without a payload (the naturals) is no list and stays
open Rel.Programs.prelude in
rel_program fixNat where
    obj G(X) = 1 + X
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

/-- error: line 42, col 17: fix(…) is the list [A]; write [A] -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixListL where
    obj A = {a1,a2}
    obj G(X) = 1 + (A×X)
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

/-- error: line 51, col 17: fix(…) is the list [A]; write [A] -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixListR where
    obj A = {a1,a2}
    obj G(X) = 1 + (X×A)
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

/-- error: line 60, col 17: fix(…) is the non-empty list, a sub-object of [A]; write [A] and use fold1 -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixListNE where
    obj A = {a1,a2}
    obj G(X) = A + (A×X)
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

end Rel.Lang.TestFixObj
