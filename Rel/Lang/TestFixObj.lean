import Rel.Programs.Prelude

/-! FIXF-8a: a parametric object `obj G(X) = 1 + X×A` is a `PF` with numbered positions. `G(B)` is an object, `G(R)` its
    relator (`PF.map`), `fix(G)` the initial algebra (`Obj.fix`); `fix` of a position under `[ ]` is refused naming
    the position. -/

namespace Rel.Lang.TestFixObj

-- `inr` is natural for `G(r)`: `inr G(r) = (r×𝟙) inr`, the `X×A` summand of `PF.map` (`inl° 𝟙 inl ∪ inr° ⟨π₁r, π₂⟩ inr`)
open Rel.Programs.prelude in
rel_program fixObj where
    obj N = 0…2
    obj A = {a1,a2}
    obj G(X) = 1 + (X×A)
    obj T = fix(G)
    r : N ⟶ N ≜ {(0,1),(0,2)}
    t : T ⟶ T ≜ 𝟙
    test inr G(r) = (r × 𝟙) inr

/-- error: line 24, col 21: fix(H): the position X is under [ ], a composite with the list functor T, which is no PF node; the position must be bare -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixObjList where
    obj H(X) = 1 + [X]
    obj U = fix(H)
    idU : U ⟶ U ≜ 𝟙

end Rel.Lang.TestFixObj
