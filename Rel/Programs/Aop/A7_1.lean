module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §7.1 (`AOP/A7_1.lean`, companion `07-optimisation.typ`), as Lean declarations

A set's members are `elems ∋`; `τ = Λ(𝟙)`; `Λ(S)` has a set at every point where the premise `dom(Λ(S)) = 𝟙` holds.
`lamCompEst` states freyd's `S ∩ (S° \ (Q° ∪ ran S))` as `S ∩ (S° \ (Q ∪ 𝟙)°)`: the two agree under `S ∩`, and
the second is what the division laws give.

Not ported:
- lamCompEstContext (07-optimisation.typ:30): `est` reads `Q` only between members of one image, a pointwise
  argument no allegory law states.
- powerRelMapCompEst (07-optimisation.typ:33): moving `E(f)` through `est` needs `f`'s image of a set, which has
  no point-free law here.
- powerRel_comp_est_le (07-optimisation.typ:196), powerRel_est_le_bigUnion (:212): `powerRel` has no closed Rel
  term; powerRel_est_eq_bigUnion (:39) is `estUnion`, stated on `Λ(S) E(…)` in its place. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C : Obj}

/-- companion §7.1.3 (7.2) (p.49): `S∋ (∈ \ R) = S° \ R`, as `Λ(S)` is a map. -/
theorem lamCompLb (S : B ⟶ A) (R : A ⟶ C) (h : dom (Λ S) = 𝟙) : Λ S ≫ ((elems ≫ ∋)° \ R) = S° \ R :=
  calc Λ S ≫ ((elems ≫ ∋)° \ R) = (Λ S)° \ ((elems ≫ ∋)° \ R) := by
        rel_step [] (ldivMap (X := (elems ≫ ∋)° \ R) h (lamSimple S))
    _ = ((elems ≫ ∋)° ≫ (Λ S)°) \ R := by rel_step [] (Core.DivisionAllegory.ldiv_comp (C := Core.RelObj) (elems ≫ ∋)° (Λ S)° R)
    _ = S° \ R := by rel_step [] (lamEps S h)

/-- companion §7.1.2 (7.1) (p.49): `∋𝟙 (∈ \ R) = R`, §7.1.3 at `S = 𝟙`. -/
theorem singletonMapCompLb (R : A ⟶ C) : τ ≫ ((elems ≫ ∋)° \ R) = R :=
  calc τ ≫ ((elems ≫ ∋)° \ R) = Λ 𝟙 ≫ ((elems ≫ ∋)° \ R) := by rel_step [τ] rfl
    _ = 𝟙° \ R := by rel_step [] (lamCompLb 𝟙 R (lamSimpleEntire (le_of_eq (by rel_step [] rfl))))
    _ = R := by rel_step [] (ldivId R)

/-- Freyd.Alg.mem_leftDiv_eq (00-laws.typ:453): `∋° \ Z = (∋° \ ∋°) Λ(Z°)°`, dividing by the map `Λ(Z°)`. -/
theorem memLeftDivEq (Z : A ⟶ C) (h : dom (Λ Z°) = 𝟙) :
    (elems ≫ ∋)° \ Z = ((elems ≫ ∋)° \ (elems ≫ ∋)°) ≫ (Λ Z°)° :=
  calc (elems ≫ ∋)° \ Z = (elems ≫ ∋)° \ (Λ Z° ≫ elems ≫ ∋)° := by rel_step [] (lamEps Z° h)
    _ = (elems ≫ ∋)° \ ((elems ≫ ∋)° ≫ (Λ Z°)°) := by rel_step [] rfl
    _ = (elems ≫ ∋)° \ ((elems ≫ ∋)° / Λ Z°) := by rel_step [] (divMap (X := (elems ≫ ∋)°) h (lamSimple Z°))
    _ = ((elems ≫ ∋)° \ (elems ≫ ∋)°) / Λ Z° := ldivRdiv (elems ≫ ∋)° (elems ≫ ∋)° (Λ Z°)
    _ = ((elems ≫ ∋)° \ (elems ≫ ∋)°) ≫ (Λ Z°)° := divMap h (lamSimple Z°)

/-- AOP §7.1 `min R = ∈ ∩ (R / ∋)°`, `∈` of a set being `elems ≫ ∋`: `est(S) = ∈ ⊓ ∈° \ (S ⊔ 𝟙)°`; the one place
    that reads `est`'s body, so a change of `est` changes this proof only. -/
theorem estLdiv (S : B ⟶ B) : est S = elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)° :=
  calc (est S : B.P ⟶ B)
      = elems ≫ ∋ ⊓ ((S ⊔ 𝟙) / (elems ≫ ∋))° := by rel_step [est] rfl
    _ = elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (S ⊔ 𝟙)° := by rel_step [] (recipRdiv (S ⊔ 𝟙) (elems ≫ ∋))

/-- AOP §7.1 `min R ⊆ R / ∋` read through `elems`: a member below the least one is `R`-related or equal to it. -/
theorem estLb (R : B ⟶ B) : (∋° ≫ elems°) ≫ est R ≤ (R ⊔ 𝟙)° :=
  calc ((∋° ≫ elems°) ≫ est R : B ⟶ B)
      = (∋° ≫ elems°) ≫ (elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (R ⊔ 𝟙)°) := by rel_step [] (estLdiv R)
    _ ≤ (∋° ≫ elems°) ≫ ((∋° ≫ elems°) \ (R ⊔ 𝟙)°) := by rel_step [] (inf_le_right (a := elems ≫ ∋) (b := (∋° ≫ elems°) \ (R ⊔ 𝟙)°))
    _ ≤ (R ⊔ 𝟙)° := by rel_step [] (ldivCancel (∋° ≫ elems°) (R ⊔ 𝟙)°)

/-- companion §7.1.5 (7.5) (p.50): the least member of `S`'s image, `estLdiv` through the map `Λ(S)`,
    which distributes over the meet and divides as its converse (`lamCompLb`). -/
theorem lamCompEst (S : B ⟶ A) (Q : A ⟶ A) (h : dom (Λ S) = 𝟙) : Λ S ≫ est Q = S ⊓ S° \ (Q ⊔ 𝟙)° :=
  calc (Λ S ≫ est Q : B ⟶ A)
      = Λ S ≫ (elems ≫ ∋ ⊓ (∋° ≫ elems°) \ (Q ⊔ 𝟙)°) := by rel_step [] (estLdiv Q)
    _ = Λ S ≫ elems ≫ ∋ ⊓ Λ S ≫ ((∋° ≫ elems°) \ (Q ⊔ 𝟙)°) := by
        rel_step [] (Core.Allegory.simple_comp_inf (C := Core.RelObj) (lamSimple S) (elems ≫ ∋) ((∋° ≫ elems°) \ (Q ⊔ 𝟙)°))
    _ = S ⊓ Λ S ≫ ((∋° ≫ elems°) \ (Q ⊔ 𝟙)°) := by rel_step [] (lamEps S h)
    _ = S ⊓ S° \ (Q ⊔ 𝟙)° := by rel_step [] (lamCompLb S (Q ⊔ 𝟙)° h)

/-- companion 7.2.5e (p.61), its reason "est of a singleton is its element": for a simple `P`,
`Λ(P) est(Q) = P`. -/
theorem estMap (P : B ⟶ A) (Q : A ⟶ A) (hs : P° ≫ P ≤ 𝟙) : Λ P ≫ est Q = P :=
  calc Λ P ≫ est Q = P ⊓ P° \ (Q ⊔ 𝟙)° := lamCompEst P Q (lamSimpleEntire hs)
    _ = P ⊓ P° \ (Q° ⊔ 𝟙) := by rel_step [] (Core.Rel.recip_union Q 𝟙)
    _ = P := by rel_step [] (inf_of_le_left (GaloisConnection.le_u (Core.Rel.galois_ldiv P°) (le_trans hs (le_sup_right (a := Q°)))))

/-- `Λ(X) est(Q)` is entire where `X` is, `Λ X` is, and `Q` made reflexive is a total preorder: every
    finite nonempty set has a `Q`-extreme (`maxEntire`). -/
theorem lamEstEntire (X : C ⟶ B) (Q : B ⟶ B) (hl : dom (Λ X) = 𝟙) (hX : dom X = 𝟙)
    (ht : (Q ⊔ 𝟙) ≫ (Q ⊔ 𝟙) ≤ Q ⊔ 𝟙) (hc : ⊤ ≤ (Q ⊔ 𝟙) ⊔ (Q ⊔ 𝟙)°) : dom (Λ X ≫ est Q) = 𝟙 :=
  calc dom (Λ X ≫ est Q) = dom (X ⊓ X° \ (Q ⊔ 𝟙)°) := by rel_step [] (lamCompEst X Q hl)
    _ = 𝟙 := by rel_step [] (maxEntire X (Q ⊔ 𝟙) hl hX le_sup_right ht hc)

/-- Freyd.Alg.powerRel_est_eq_bigUnion (07-optimisation.typ:39) with Freyd.Alg.Λ_absorption: the greatest over the
`S`-image of each member's greatest `P`-value is the greatest `(S P)`-value; companion (7.2.5b) p. 59 uses it at
`S = suffix`, `P = prefix sum`. -/
theorem estUnion (S : C ⟶ B) (P : B ⟶ A) (Q : A ⟶ A) (hS : dom (Λ S) = 𝟙) (hP : dom (Λ P) = 𝟙)
    (hSX : dom (Λ (S ≫ Λ P ≫ est Q)) = 𝟙) (hSP : dom (Λ (S ≫ P)) = 𝟙)
    (htr : (Q ⊔ 𝟙) ≫ (Q ⊔ 𝟙) ≤ Q ⊔ 𝟙) (hX : dom (P ⊓ P° \ (Q ⊔ 𝟙)°) = 𝟙) :
    Λ S ≫ E (Λ P ≫ est Q) ≫ est Q = Λ (S ≫ P) ≫ est Q :=
  calc Λ S ≫ E (Λ P ≫ est Q) ≫ est Q
        = Λ (S ≫ Λ P ≫ est Q) ≫ est Q := by rel_step [] (absorption S (Λ P ≫ est Q) hS)
    _ = (S ≫ Λ P ≫ est Q) ⊓ (S ≫ Λ P ≫ est Q)° \ (Q ⊔ 𝟙)° := by
        rel_step [] (lamCompEst _ Q hSX)
    _ = (S ≫ (P ⊓ P° \ (Q ⊔ 𝟙)°)) ⊓ (S ≫ (P ⊓ P° \ (Q ⊔ 𝟙)°))° \ (Q ⊔ 𝟙)° := by
        rel_step [] (lamCompEst P Q hP)
    _ = (S ≫ P) ⊓ (S ≫ P)° \ (Q ⊔ 𝟙)° := by rel_step [] (estComp S P (Q ⊔ 𝟙) htr hX)
    _ = Λ (S ≫ P) ≫ est Q := by rel_step [] (lamCompEst (S ≫ P) Q hSP)

/-- companion §7.1.5 (7.5) (p.50) at `S = 𝟙`: `τ est(Q) = 𝟙 ∩ (Q ∪ 𝟙)°`. -/
theorem singletonMapCompEst (Q : A ⟶ A) : τ ≫ est Q = 𝟙 ⊓ (Q ⊔ 𝟙)° :=
  calc τ ≫ est Q = Λ 𝟙 ≫ est Q := by rel_step [τ] rfl
    _ = 𝟙 ⊓ 𝟙° \ (Q ⊔ 𝟙)° := by rel_step [] (lamCompEst 𝟙 Q (lamSimpleEntire (le_of_eq (by rel_step [] rfl))))
    _ = 𝟙 ⊓ (Q ⊔ 𝟙)° := by rel_step [] (ldivId (Q ⊔ 𝟙)°)

/-- companion §7.1.4 (7.3) (p.49): `union (∈ \ R) = ∈ \ (∈ \ R)`, §7.1.3 at `S = ∋ ∋`. -/
theorem bigUnionCompLb (R : A ⟶ C) (h : dom (Λ (∋ ≫ ∋ : A.L.L ⟶ A)) = 𝟙) :
    Λ (∋ ≫ ∋) ≫ ((elems ≫ ∋)° \ R) = ∋° \ (∋° \ R) :=
  calc Λ (∋ ≫ ∋) ≫ ((elems ≫ ∋)° \ R) = (∋ ≫ ∋)° \ R := by rel_step [] (lamCompLb (∋ ≫ ∋) R h)
    _ = ∋° \ (∋° \ R) := by rel_step [] (Core.DivisionAllegory.ldiv_comp (C := Core.RelObj) («∋» (A := A))° («∋» (A := A.L))° R)

end Rel.Programs.Aop

