module

public import Rel.Core.Relator
public import Rel.Core.Allegory
public import Rel.Core.Initial

@[expose] public section

/-! # The power relator on types (B&dM §5.4)

`P(R)` is `DivisionAllegory.powerRel` over a membership (`powerOf`); `power` is the one at `Core.Rel`'s `∈`, each law
the class law at `RelObj`. -/

namespace Rel.Core
open CategoryTheory

/-- The power relator over a membership `m X : P X ⟶ X` (B&dM §5.4): `F(R)` is `DivisionAllegory.powerRel`
    (Egli–Milner), so `map_mono`, `map_recip` and `map_comp`'s `≥` are the class laws at any membership. A membership
    adds `map_id` (it tells sets apart, `powerRel_id_of_ext`) and `map_comp`'s `≤` (a set of middle witnesses exists):
    a `PowerAllegory` has both from `Λ` (`power`); `Obj`'s finite sets prove the second by choosing finitely many. -/
def Relator.powerOf {O : Type u} {El : O → Type} (P : O → O) (m : ∀ X, RelObj.of (El (P X)) ⟶ RelObj.of (El X))
    (map_id : ∀ X, DivisionAllegory.powerRel (m X) (m X) (𝟙 _) = 𝟙 _)
    (comp_le : ∀ {X Y Z : O} (R : RelObj.of (El X) ⟶ RelObj.of (El Y)) (S : RelObj.of (El Y) ⟶ RelObj.of (El Z)),
      DivisionAllegory.powerRel (m X) (m Z) (R ≫ S) ≤
        DivisionAllegory.powerRel (m X) (m Y) R ≫ DivisionAllegory.powerRel (m Y) (m Z) S) :
    Relator El where
  F := P
  map R := DivisionAllegory.powerRel (m _) (m _) R
  map_mono h := DivisionAllegory.powerRel_mono (C := RelObj) h
  map_id := map_id
  map_comp R S := le_antisymm (DivisionAllegory.powerRel_comp_le (C := RelObj) R S) (comp_le R S)
  map_recip R := DivisionAllegory.powerRel_recip (C := RelObj) R

open Allegory in
/-- `m` is the membership of `powerOf` (B&dM §5.4, p.133): `lax` is `powerRel_comp_le_comp`; `all` is `le_powerRel_iff` at
    the coreflexive `W = 𝟙 ⊓ (m Q) / m`, `W m ≤ m Q` by division and `m° W = (W m)° ≤ (m Q)° = Q m°`. -/
def Membership.powerOf {O : Type u} {El : O → Type} {P : O → O} {m : ∀ X, RelObj.of (El (P X)) ⟶ RelObj.of (El X)}
    {hid hcomp} : Membership (Relator.powerOf P m hid hcomp) where
  mem X := m X
  lax R := DivisionAllegory.powerRel_comp_le_comp (C := RelObj) R
  all {B Q} hQ :=
    have h1 : (𝟙 _ ⊓ DivisionAllegory.rdiv (m B ≫ Q) (m B)) ≫ m B ≤ m B ≫ Q :=
      (DivisionAllegory.galois_rdiv (m B) _ _).2 inf_le_right
    DivisionAllegory.le_powerRel_iff.2 ⟨h1,
      calc (m B)° ≫ (𝟙 _ ⊓ DivisionAllegory.rdiv (m B ≫ Q) (m B))
          = ((𝟙 _ ⊓ DivisionAllegory.rdiv (m B ≫ Q) (m B)) ≫ m B)° := by rw [recip_comp, corefl_recip inf_le_left]
        _ ≤ (m B ≫ Q)° := recip_mono h1
        _ = Q ≫ (m B)° := by rw [recip_comp, corefl_recip (C := RelObj) (X := .of (El B)) hQ]⟩

/-- The power relator `P` on types (B&dM §5.4): `F(α) = Set α` at `PowerAllegory`'s `∋`, whose `powerRel_id` and
    `powerRel_comp` (through `Tabular`) are the two laws a membership adds. -/
def Relator.power : Relator (O := Type) :=
  Relator.powerOf (El := fun α => α) Set (fun α => PowerAllegory.mem (C := RelObj) (.of α))
    (fun α => PowerAllegory.powerRel_id (C := RelObj) (X := .of α))
    fun R S => (PowerAllegory.powerRel_comp (C := RelObj) (X := .of _) (Y := .of _) (Z := .of _) R S).ge

/-- `PowerAllegory.mem` is the membership of `P`: `Membership.powerOf` at `∋`, its `mem` the class's by definition. -/
def Membership.power : Membership Relator.power := Membership.powerOf



namespace Rel
open Rel.Core.Rel
open scoped Computability

/-- companion `closure-tails` (p.158), freyd `Λ_star`: `Λ(R∗) = ⟨Λ𝟙, Λ(R R∗)⟩ ∪`, the unfolding (6.7) under `Λ`.
    `PowerAllegory` carries no star, so the law is stated at `RelObj`, where `R∗` is Mathlib's `kstar`. -/
theorem lam_kstar {α : Type} (R : _root_.Rel α α) :
    (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of α) (R∗ : _root_.Rel α α) : _root_.Rel α (Set α)) =
      rpair (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of α) (𝟙 α))
        (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of α) (R ≫ R∗ : _root_.Rel α α)) ≫
          graph (fun p : Set α × Set α => p.1 ∪ p.2) :=
  calc (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of α) (R∗ : _root_.Rel α α) : _root_.Rel α (Set α))
    -- (6.7) R∗ = 𝟙 ∪ R R∗
    _ = PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of α) (𝟙 α ⊔ R ≫ R∗ : _root_.Rel α α) :=
        congrArg _ one_add_mul_kstar.symm
    -- (8.3.2c) Λ(P ∪ Q) = ⟨ΛP, ΛQ⟩ ∪
    _ = _ := lam_sup _ _

end Rel

end Rel.Core
