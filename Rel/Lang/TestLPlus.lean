import Rel.Programs.Prelude

/-! SET-TYPE step 5: a declared `L⁺(A) = μ(A + A×X)` is the object `Obj.nonEmpty A`, no array. `toList` and
    `toNonEmpty` convert, `⦇w, S⦈` over it is `toList` then `fold1`, `α` at it is the row `α`, a map, so `P(al)` runs
    as `E(al)` (`Tm.isMap`, `doc/finished/set-type.zh.typ` U1), and `[A]` where `L⁺(A)` is expected is refused. -/

namespace Rel.Lang.TestLPlus

open Rel.Programs.prelude in
rel_program lplus where
    obj ℕ = 0…9
    obj F(A, X) = A + (A×X)
    obj L⁺(A) = μ(F(A))
    cp : F(A, P B) ⟶ P F(A,B) ≜ Λ(F(𝟙,∋(P(B))))
    al : F(A, L⁺ A) ⟶ L⁺ A ≜ α(F(A,L⁺(A)), L⁺(A))
    cost : L⁺ ℕ ⟶ ℕ ≜ ⦇𝟙, plus⦈
    -- CylinderList's `N(al)` and `N(cp P(al))`, its `N` the list map `L` without the relator's theorem rows
    nal : [F(ℕ, L⁺ ℕ)] ⟶ [L⁺ ℕ] ≜ L(al)
    ncp : [F(ℕ, P L⁺ ℕ)] ⟶ [P L⁺ ℕ] ≜ L(cp P(al))
    obj K = {a,b}
    x : K ⟶ [[ℕ]] ≜ {(a,[1 2] [3]), (b,[[4]])}
    l : K ⟶ [ℕ] ≜ {(a,1 2 3), (b,[4])}
    m : K ⟶ ℕ ≜ {(a,1), (b,2)}
    j : ℕ ⟶ F(ℕ, L⁺ ℕ) ≜ inl
    jp : ℕ ⟶ F(ℕ, P L⁺ ℕ) ≜ inl
    test x toNonEmpty toList = x
    test l toNonEmpty cost = {(a,6), (b,4)}
    -- `L⁺(A)` under the untaken side of a sum: its filler is the default cell `[A.dflt]` (`Vals.zeros`)
    test m j [𝟙, π₁] = m
    test m j al toList = {(a,[1]), (b,[2])}
    test ⟨m, l toNonEmpty⟩ inr al toList = {(a,1 1 2 3), (b,2 4)}
    test l L(j) nal L(toList) = {(a,[1] [2] [3]), (b,[[4]])}
    test l L(jp) ncp = l L(j al Λ(𝟙))
    test l L(⟨𝟙, j al Λ(𝟙)⟩ inr) ncp = l L(⟨𝟙, j al⟩ inr al Λ(𝟙))

/-- error: line 46, col 12: the source of the right factor of a composition: [A] is an array, L⁺(A) holds the non-empty lists; write `toNonEmpty` -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program lplusArr where
    obj ℕ = 0…9
    obj F(A, X) = A + (A×X)
    obj L⁺(A) = μ(F(A))
    cost : L⁺ ℕ ⟶ ℕ ≜ ⦇𝟙, plus⦈
    obj K = {a}
    l : K ⟶ [ℕ] ≜ {(a,1 2)}
    test l cost = {(a,3)}

end Rel.Lang.TestLPlus
