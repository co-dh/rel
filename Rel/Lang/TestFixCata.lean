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

end Rel.Lang.TestFixCata
