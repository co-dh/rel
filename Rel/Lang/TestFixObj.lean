import Rel.Programs.Prelude

/-! FIXF-8a: a parametric object `obj G(X) = 1 + X×A×X` is a `PF` with numbered positions. `G(B)` is an object,
    `G(R)` its relator (`PF.map`), `fix(G)` the initial algebra (`Obj.fix`); `fix` of a position under `[ ]` is
    refused naming the position. LF-6a: `fix(G)` of a chain (every row at most one `X`) with a payload is a list view
    (`1+A×X`, `1+X×A`, `A+A×X`: object `[A]`); any other such chain is refused. -/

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

-- LF-6a (design H): the three list forms are accepted
open Rel.Programs.prelude in
rel_program fixListL where
    obj A = {a1,a2}
    obj G(X) = 1 + (A×X)
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

open Rel.Programs.prelude in
rel_program fixListR where
    obj A = {a1,a2}
    obj G(X) = 1 + (X×A)
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

open Rel.Programs.prelude in
rel_program fixListNE where
    obj A = {a1,a2}
    obj G(X) = A + (A×X)
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

/-- error: line 64, col 17: fix(…): a chain with a payload is a list; the accepted forms are 1 + A×X and 1 + X×A (the list [A]) and A + A×X (the non-empty list) -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixListBad where
    obj A = {a1,a2}
    obj G(X) = (A×X) + 1
    obj T = fix(G)
    idT : T ⟶ T ≜ 𝟙

end Rel.Lang.TestFixObj
