module

public import Rel.Core.Relator
public import Rel.Core.Allegory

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

section
variable {O : Type u} {El : O → Type} {P : O → O} {m : ∀ X, RelObj.of (El (P X)) ⟶ RelObj.of (El X)} {hid hcomp}
  {X Y : O} (R : _root_.Rel (El X) (El Y))

/-- `P(R) ∋ ≤ ∋ R`, `∋` lax natural (B&dM p.133): `DivisionAllegory.powerRel_comp_le_comp` on `Rel`. -/
theorem powerOf_map_comp_le : Relation.Comp ((Relator.powerOf P m hid hcomp).map R) (m Y) ≤ Relation.Comp (m X) R :=
  DivisionAllegory.powerRel_comp_le_comp (C := RelObj) R

/-- `∋° P(R) ≤ R ∋°`: `DivisionAllegory.recip_comp_powerRel_le` on `Rel`. -/
theorem recip_comp_powerOf_map_le :
    Relation.Comp (flip (m X)) ((Relator.powerOf P m hid hcomp).map R) ≤ Relation.Comp R (flip (m Y)) :=
  DivisionAllegory.recip_comp_powerRel_le (C := RelObj) R

end

/-- The power relator `P` on types (B&dM §5.4): `F(α) = Set α` at `PowerAllegory`'s `∋`, whose `powerRel_id` and
    `powerRel_comp` (through `Tabular`) are the two laws a membership adds. -/
def Relator.power : Relator (O := Type) :=
  Relator.powerOf (El := fun α => α) Set (fun α => PowerAllegory.mem (C := RelObj) (.of α))
    (fun α => PowerAllegory.powerRel_id (C := RelObj) (X := .of α))
    fun R S => (PowerAllegory.powerRel_comp (C := RelObj) (X := .of _) (Y := .of _) (Z := .of _) R S).ge

end Rel.Core
