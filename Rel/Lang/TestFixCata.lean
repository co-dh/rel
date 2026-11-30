import Rel.Programs.Prelude

/-! FIXF-10i: the empty table through a `fix F` side. `T = fix(1+X)`, `depth ≜ ⦇[{(∗,0)}, s]⦈`; `𝟘(K,T) depth` runs
    on `Vals.none (.fix F)`, no cell over a payload of no row. `three depth` (the tree `inr (inr (inr (inl ∗)))`) is
    FIXF-10j: it fails "a leaf on demand ran with its domain unknown", even on the one-node tree `inl ∗`. -/

namespace Rel.Lang.TestFixCata

open Rel.Programs.prelude in
rel_program fixCataNat where
    obj N(X) = 1 + X
    obj T = fix(N)
    obj K = {a}
    obj I = 0…9
    s : I ⟶ I ≜ {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9)}
    three : K ⟶ T ≜ {(a,∗)} inl α(N(T), T) inr α(N(T), T) inr α(N(T), T) inr α(N(T), T)
    depth : T ⟶ I ≜ ⦇[{(∗,0)}, s]⦈
    dz : K ⟶ I ≜ 𝟘(K,T) depth
    print dz

#guard fixCataNat.prints == ["dz = {}"]
#guard (fixCataNat.expanded.map fun (x, ⟨_, _, c⟩) => (x, match c with | .ok t => some t.n.toNat | .error _ => none)) ==
  [("s", some 9), ("three", some 1), ("dz", some 0)]

-- FIXF-12d: the type functor `T(s) = ⦇L(s, 𝟙) α⦈` on `fix(L(N))` maps the payload of the tree `2 :: nil` to `3 :: nil`
-- (run today as a cata, `GenK.cata`; the column map `Tab.treeMap` hook is not in `Tm.gen` yet)
open Rel.Programs.prelude in
rel_program fixTreeMap where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = 1 + (A×X)
    obj T = fix(L(N))
    s : N ⟶ N ≜ {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,0)}
    t0 : K ⟶ T ≜ {(a,∗)} inl α(L(N, T), T)
    t1 : K ⟶ T ≜ ⟨{(a,2)}, t0⟩ inr α(L(N, T), T)
    inc : T ⟶ T ≜ ⦇L(s, 𝟙) α(L(N, T), T)⦈
    t3 : K ⟶ T ≜ ⟨{(a,3)}, t0⟩ inr α(L(N, T), T)
    y : K ⟶ T ≜ t1 inc
    test y = t3
    print y

#guard fixTreeMap.prints == ["y = {(a, ?)}"]

end Rel.Lang.TestFixCata
