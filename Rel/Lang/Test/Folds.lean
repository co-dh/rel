import Rel.Lang.Test.Common

namespace Rel.Lang.Test

open Tab Rel.Lang Rel.Alg Rel

open Rel.Programs.prelude in
/-- Object variables (§e): `uq : α ⟶ β` at `X ⟶ N` and at `N ⟶ X` against the ground copies `uX`, `uN`; and
    `d : α ⟶ α` given `Fm : K ⟶ X×X`, which `α ⟶ α` reads as a family, against `d` of each fibre. -/
rel_program objVars where
    obj X = {A,B,C}
    obj N = {x,y,z}
    obj K = 0…2
    uq(R : A ⟶ B) : A ⟶ B ≜ R ∩ (R°\𝟙)
    uX(R : X ⟶ N) : X ⟶ N ≜ R ∩ (R°\𝟙)
    uN(R : N ⟶ X) : N ⟶ X ≜ R ∩ (R°\𝟙)
    R₁ : X ⟶ N ≜ {(A,x),(A,y),(B,z)}
    R₂ : N ⟶ X ≜ {(x,A),(y,B),(y,C),(z,C)}
    a₁ : X ⟶ N ≜ uq(R₁)
    b₁ : X ⟶ N ≜ uX(R₁)
    a₂ : N ⟶ X ≜ uq(R₂)
    b₂ : N ⟶ X ≜ uN(R₂)
    d(R : A ⟶ A) : A ⟶ A ≜ R ∩ (R°\𝟙)
    F₀ : X ⟶ X ≜ {(A,B),(A,C)}
    F₁ : X ⟶ X ≜ {(A,B),(B,C)}
    F₂ : X ⟶ X ≜ {(A,A),(B,A),(B,B),(C,A)}
    Fm : K ⟶ X×X ≜ {(0,0)}⊤(K,X)⟨𝟙,F₀⟩ ∪ ({(1,1)}⊤(K,X)⟨𝟙,F₁⟩) ∪ ({(2,2)}⊤(K,X)⟨𝟙,F₂⟩)
    dF : K ⟶ X×X ≜ d(Fm)
    d₀ : X ⟶ X ≜ d(F₀)
    d₁ : X ⟶ X ≜ d(F₁)
    d₂ : X ⟶ X ≜ d(F₂)

#guard let o := objVars.expanded
  let g (n : String) := get o n .long .long
  (g "a₁").map (·.toList) == (g "b₁").map (·.toList) &&
    (g "a₂").map (·.toList) == (g "b₂").map (·.toList) &&
    (g "a₁").map (·.toList) == some [(1, 2)] &&
    (g "a₂").map (·.n) == some 2 &&
    [((0 : Int64), "d₀"), (1, "d₁"), (2, "d₂")].all fun (k, n) =>
      match get o "dF" .long XX, g n with
      | some F, some R =>
        let f := (F.toList.filter (·.1 == k)).map (·.2)
        f.all R.toList.contains && R.toList.all f.contains && (k == 0 || !f.isEmpty)
      | _, _ => false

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
