import Rel.Programs.Prelude

/-! FIXF-10i, 10k: tables through a `fix F` side. `T = fix(1+X)`, `depth ≜ ⦇[{(∗,0)}, s]⦈`; `𝟘(K,T) depth` runs
    on `Vals.none (.fix F)`; `three depth` (the tree `inr (inr (inr (inl ∗)))`) runs its `α°` on demand
    (`Tab.alphaConv`) and `depth` as `GenK.cata`. -/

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
    d3 : K ⟶ I ≜ three depth
    print dz
    print d3

#guard fixCataNat.prints == ["dz = {}", "d3 = {(a, 3)}"]

/-- Whether a `hylo` node of `t` has a body `p` matches, read off the term `Tm.gen` runs. -/
partial def hasHylo (p : {A B : Obj} → Nat → Tm A B → Bool) {A B : Obj} : Tm A B → Bool
  | .hylo k _ b => p k b || hasHylo p b
  | .call _ _ _ _ b => hasHylo p b
  | .comp R S => hasHylo p R || hasHylo p S
  | _ => false

-- FIXF-10l: the numbered terms (`Code.program`), `α°` wrapped in slot calls (`call [] _slot.k`): `depth`'s body is
-- `(α° ≫ F(k)) ≫ h` read through them (`Tm.CataPeel`), so `Tm.gen` runs it as `GenK.cata`
#guard (Code.program fixCataNat.proof.input).1.any fun ⟨_, _, t⟩ => hasHylo (fun k b => (Tm.cataOf? k _ _ b).isSome) t
#guard (fixCataNat.expanded.map fun (x, ⟨_, _, c⟩) => (x, match c with | .ok t => some t.n.toNat | .error _ => none)) ==
  [("s", some 9), ("three", some 1), ("dz", some 0), ("d3", some 1)]

-- `d3` re-read is `three` then `depth`'s hylo, which `Tm.cataOf?` matches: `Tm.gen` runs it as `GenK.cata`
-- (`F.places = 1`, 64-bit words)
run_meta do
  match ← Expand.reread `Rel.Lang.TestFixCata.fixCataNat (check := false) with
  | .error e => throwError "re-reading fixCataNat: {e}"
  | .ok (ds, _, _, _, _, _, _) => match ds.lookup "d3" with
    | some ⟨_, _, .comp _ (.hylo k _ b)⟩ => unless (Tm.cataOf? k _ _ b).isSome do throwError "d3: Tm.cataOf? is none"
    | _ => throwError "d3 is not `three` then a hylo"

-- FIXF-12d: the type functor `T(s) = ⦇L(s, 𝟙) α⦈` on `fix(L(N))` maps the payload of the tree `2 :: nil` to `3 :: nil`
-- (`fix(1 + (A×X))` is a list since LISTFIX: `inc` runs as a `foldr`, no hylo; see `fixTreeMapBin` below)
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

#guard fixTreeMap.prints == ["y = {(a, inr (3, inl ()))}"]

-- FIXF-12e: `fix(1 + (A×X))` above is a list since LISTFIX (`α` = `[nil, cons]`, `inc` a `foldr`), and so is
-- `fix(A + (A×X))`; the binary tree `fix(A + (X×X))` stays a `fix` and keeps the hylo `⦇L(s, 𝟙) α⦈`
open Rel.Programs.prelude in
rel_program fixTreeMapBin where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = A + (X×X)
    obj T = fix(L(N))
    s : N ⟶ N ≜ {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,0)}
    inc : T ⟶ T ≜ ⦇L(s, 𝟙) α(L(N, T), T)⦈
    dz : K ⟶ T ≜ 𝟘(K,T) inc
    print dz

#guard fixTreeMapBin.prints == ["dz = {}"]

-- the numbered terms (`Code.program`, what `Tm.gen` runs): `inc`'s body, its closed parts wrapped in slot calls
-- (`call [] _slot.k`), is `(α° ≫ F(k)) ≫ (F(s, 𝟙) ≫ α)` read through them (`Tm.Peel`)
#guard (Code.program fixTreeMapBin.proof.input).1.any fun ⟨_, _, t⟩ => hasHylo (fun k b => (Tm.treeMapOf? k b).isSome) t
-- `cmapOf?` refuses a map that is not `𝟙` at an `X` place
#guard (Tm.cmapOf? .long (.X 0) (.X 0) Tm.zero).isNone

-- FIXF-12g: `inc` on the binary tree `bin(tip 2, tip 3)` runs as `GenK.treeMap` (one pass over the shape rows); the
-- node path stops at `α°` (2 `X` places per row), so the passing `test` is the treeMap path.
open Rel.Programs.prelude in
rel_program fixTreeMapBin2 where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = A + (X×X)
    obj T = fix(L(N))
    s : N ⟶ N ≜ {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,0)}
    inc : T ⟶ T ≜ ⦇L(s, 𝟙) α(L(N, T), T)⦈
    l2 : K ⟶ T ≜ {(a,2)} inl α(L(N, T), T)
    l3 : K ⟶ T ≜ {(a,3)} inl α(L(N, T), T)
    l4 : K ⟶ T ≜ {(a,4)} inl α(L(N, T), T)
    t23 : K ⟶ T ≜ ⟨l2, l3⟩ inr α(L(N, T), T)
    t34 : K ⟶ T ≜ ⟨l3, l4⟩ inr α(L(N, T), T)
    y : K ⟶ T ≜ t23 inc
    test y = t34
    print y

#guard fixTreeMapBin2.prints == ["y = {(a, inr (inl 3, inl 4))}"]

-- FIXF-R1: `α°` at 2 `X` places per row (`Vals.alphaConvK`): `bin(bin(tip 3, tip 4), tip 5)` comes back as the pair
-- of its subtrees under `inr`, and `α` takes it back to the tree
open Rel.Programs.prelude in
rel_program fixAlphaConvBin where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = A + (X×X)
    obj T = fix(L(N))
    l3 : K ⟶ T ≜ {(a,3)} inl α(L(N, T), T)
    l4 : K ⟶ T ≜ {(a,4)} inl α(L(N, T), T)
    l5 : K ⟶ T ≜ {(a,5)} inl α(L(N, T), T)
    t34 : K ⟶ T ≜ ⟨l3, l4⟩ inr α(L(N, T), T)
    two : K ⟶ T ≜ ⟨t34, l5⟩ inr α(L(N, T), T)
    cu : K ⟶ L(N, T) ≜ two α(L(N, T), T)°
    cv : K ⟶ L(N, T) ≜ ⟨t34, l5⟩ inr
    leaf : K ⟶ L(N, T) ≜ l3 α(L(N, T), T)°
    test cu = cv
    test cu α(L(N, T), T) = two
    test leaf = {(a,3)} inl
    first : T ⟶ N ≜ ⦇[𝟙, π₁]⦈
    f3 : K ⟶ N ≜ l3 first
    f2 : K ⟶ N ≜ two first
    print f3
    print f2
    print two

-- `first ≜ ⦇[𝟙, π₁]⦈` (the leftmost tip) on a tip and on `bin(bin(tip 3, tip 4), tip 5)`
#guard fixAlphaConvBin.prints == ["f3 = {(a, 3)}", "f2 = {(a, 3)}", "two = {(a, inr (inr (inl 3, inl 4), inl 5))}"]

-- FIXF-R4: the goal-B acceptance program on `two = bin(bin(tip 3, tip 4), tip 5)`: `tips ≜ ⦇[𝟙, plus]⦈` reads both
-- children of a `bin` (12 on `two`, 3 on a tip), and the type functor `T(s) = ⦇L(s, 𝟙) α⦈` adds 1 at every tip
open Rel.Programs.prelude in
rel_program fixBinAccept where
    obj N = 0…20
    obj K = {a}
    obj L(A, X) = A + (X×X)
    obj T = fix(L(N))
    s : N ⟶ N ≜ {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12)}
    l3 : K ⟶ T ≜ {(a,3)} inl α(L(N, T), T)
    l4 : K ⟶ T ≜ {(a,4)} inl α(L(N, T), T)
    l5 : K ⟶ T ≜ {(a,5)} inl α(L(N, T), T)
    l6 : K ⟶ T ≜ {(a,6)} inl α(L(N, T), T)
    t34 : K ⟶ T ≜ ⟨l3, l4⟩ inr α(L(N, T), T)
    t45 : K ⟶ T ≜ ⟨l4, l5⟩ inr α(L(N, T), T)
    two : K ⟶ T ≜ ⟨t34, l5⟩ inr α(L(N, T), T)
    two1 : K ⟶ T ≜ ⟨t45, l6⟩ inr α(L(N, T), T)
    tips : T ⟶ N ≜ ⦇[𝟙, plus]⦈
    sl : K ⟶ N ≜ l3 tips
    s2 : K ⟶ N ≜ two tips
    test sl = {(a,3)}
    test s2 = {(a,12)}
    inc : T ⟶ T ≜ ⦇L(s, 𝟙) α(L(N, T), T)⦈
    y : K ⟶ T ≜ two inc
    test y = two1
    print s2

#guard fixBinAccept.prints == ["s2 = {(a, 12)}"]

-- the run path of each test line, read off the re-read terms `Tm.gen` runs: `s2`'s hylo is a catamorphism
-- (`Tm.cataOf?`) at 2 `X` places, so `GenK.cata`'s function path (`Tab.cataFnStep`, checked below); `y`'s is `T(s)`
-- (`Tm.treeMapOf?`), so `GenK.treeMap`
run_meta do
  match ← Expand.reread `Rel.Lang.TestFixCata.fixBinAccept (check := false) with
  | .error e => throwError "re-reading fixBinAccept: {e}"
  | .ok (ds, _, _, _, _, _, _) =>
    match ds.lookup "s2" with
    | some ⟨_, _, .comp _ (.hylo k _ b)⟩ =>
      unless (Tm.treeMapOf? k b).isNone do throwError "s2: Tm.treeMapOf? matches"
      match Tm.cataOf? k _ _ b with
      | some ⟨F, _, _⟩ => unless F.places = 2 do throwError "s2: {F.places} X places, not 2"
      | none => throwError "s2: Tm.cataOf? is none"
    | _ => throwError "s2 is not `two` then a hylo"
    match ds.lookup "y" with
    | some ⟨_, _, .comp _ (.hylo k _ b)⟩ => unless (Tm.treeMapOf? k b).isSome do throwError "y: Tm.treeMapOf? is none"
    | _ => throwError "y is not `two` then a hylo"

-- FIXF-R7: `s2 = two tips` takes the function path. `GenK.cata` of `tips`'s step with an error table as its node path
-- answers `two`'s one cell, so the level run (`Tab.cataFnStep` rounds, 2 `X` places) applied and no node ran; the
-- `test s2 = {(a,12)}` above is that run's value
run_meta do
  match ← Expand.reread `Rel.Lang.TestFixCata.fixBinAccept (check := false) with
  | .error e => throwError "re-reading fixBinAccept: {e}"
  | .ok (ds, _, _, _, _, _, _) => match ds.lookup "s2" with
    | some ⟨_, _, .comp a (.hylo k _ b)⟩ => match Tm.cataOf? k _ _ b with
      | some ⟨F, e, h, _⟩ =>
        let η := Code.shares #[]
        match (a.code η).runE {} with
        | .error err => throwError "s2: `two` fails: {err}"
        | .ok t =>
          match (GenK.cata F _ (h.code η) (.tab (.error "node path"))).runE { dom := some ⟨t.n, e ▸ t.val⟩ } with
          | .ok r => unless r.n.toNat = 1 do throwError "s2: the level run gave {r.n} rows, not 1"
          | .error err => throwError "s2: the level run did not apply: {err}"
      | none => throwError "s2: Tm.cataOf? is none"
    | _ => throwError "s2 is not `two` then a hylo"

end Rel.Lang.TestFixCata
