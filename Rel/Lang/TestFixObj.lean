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

-- LF-6b: `⦇h⦈` reads its algebra from the declared view: one text, the array `[1 2 3]`, the two results of §2.2
open Rel.Programs.prelude in
rel_program fixFold where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = 1 + (A×X)
    obj R(A, X) = 1 + (X×A)
    obj NE(A, X) = A + (A×X)
    x : K ⟶ [N] ≜ {(a,1 2 3)}
    sR : fix(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈
    sL : fix(R(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈
    s1 : fix(NE(N)) ⟶ N ≜ ⦇[𝟙, π₁]⦈
    test x sR = {(a,1)}
    test x sL = {(a,0)}
    test x s1 = {(a,1)}
    test x s1 = x fold1(𝟙, π₁)
    test x 𝟙 sR = x sR
    test nil s1 = 𝟘

/-- error: line 92, col 5: `s` is declared fix(L(N)) ⟶ N, but its body is [α] ⟶ N -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixFoldBare where
    obj N = 0…9
    obj L(A, X) = 1 + (A×X)
    s : fix(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈ 𝟙

/-- error: line 100, col 27: ⦇h⦈ʳ on a declared fix(…): the declaration fixes the fold; write ⦇h⦈ -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixFoldRight where
    obj N = 0…9
    obj L(A, X) = 1 + (A×X)
    sR' : fix(L(N)) ⟶ N ≜ ⦇[{(∗,0)}, π₁]⦈ʳ

-- LF-6c: `α` at a declared view is the tree `[nil, cons]`, `[nil, snoc]`, `[τ, (𝟙×ne) cons]`; `α° α` elaborates in each view
-- (§2.5: `𝟙` on the lists, `ne` on the non-empty ones). The converse's leaves (`nil°`, `τ°`) are closed with their
-- source's universe (`closeLeaves`), so the values run: on a list `x`, `x α° α = x`, on a `ne` list it is `x ne`.
open Rel.Programs.prelude in
rel_program fixAlpha where
    obj N = 0…2
    obj L(A, X) = 1 + (A×X)
    obj R(A, X) = 1 + (X×A)
    obj NE(A, X) = A + (A×X)
    obj TL = fix(L(N))
    obj TR = fix(R(N))
    obj TN = fix(NE(N))
    aL : TL ⟶ TL ≜ α(L(N,TL), TL)° α(L(N,TL), TL)
    aR : TR ⟶ TR ≜ α(R(N,TR), TR)° α(R(N,TR), TR)
    aN : TN ⟶ TN ≜ α(NE(N,TN), TN)° α(NE(N,TN), TN)
    obj K = {a,b,c}
    x : K ⟶ [N] ≜ {(a,1 2)} ∪ ({(b,∗)} nil) ∪ ({(c,2)} τ)
    test x aL = x
    test x aR = x
    test x aN = x ne

-- FIXF-10a: `α` at a non-list `fix F` runs on the Lean path (`Tab.alpha`): the naturals' successor, one tree per row
open Rel.Programs.prelude in
rel_program fixAlphaNat where
    obj N(X) = 1 + X
    obj T = fix(N)
    obj K = {a}
    zero : K ⟶ T ≜ {(a,∗)} inl α(N(T), T)

end Rel.Lang.TestFixObj
