module

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Relator
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Data.List.Forall2
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax
public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan

@[expose] public section

namespace Rel.Core
open CategoryTheory
universe u

-- Why not Mathlib's `CategoryTheory.RelCat`: it is a 1-category whose `Hom` wraps the relation (`.rel`), with no `≤` on
-- homs and no `Bicategory`; adjunction, `PrelaxFunctor` and `OplaxTrans` need the 2-cells `R ≤ S`, and every law about
-- the root `Rel α β` would need the wrapper. This file adds only that order and the bicategory; the rest is Mathlib's.
-- §1 the locally thin bicategory of relations. Objects are a one-field structure, not `def RelObj := Type u`:
-- with the `def` form `LE (α ⟶ β)` and `Category (Rel α β)` are not found (measured, first two runs of this probe).
structure RelObj : Type (u + 1) where of ::
  carrier : Type u

instance : CategoryStruct.{u} RelObj.{u} where
  Hom X Y := Rel X.carrier Y.carrier
  id X := @Eq X.carrier
  comp R S := Relation.Comp R S

-- instance search does not see through `X ⟶ Y` (head `Quiver.Hom`), and on the bare `α → β → Prop` it finds
-- `CategoryTheory.pi`, not `Preorder.smallCategory` (measured): the order is transported by hand, once.
instance (X Y : RelObj.{u}) : BooleanAlgebra (X ⟶ Y) := inferInstanceAs (BooleanAlgebra (X.carrier → Y.carrier → Prop))

instance : Bicategory.{u, u} RelObj.{u} where
  homCategory X Y := Preorder.smallCategory (X ⟶ Y)
  whiskerLeft := fun {_ _ _} R {S T} h => homOfLE (show R ≫ S ≤ R ≫ T from fun _ c ⟨b, hR, hS⟩ => ⟨b, hR, leOfHom h b c hS⟩)
  whiskerRight := fun {_ _ _} {R S} h T => homOfLE (show R ≫ T ≤ S ≫ T from fun a _ ⟨b, hR, hT⟩ => ⟨b, leOfHom h a b hR, hT⟩)
  associator _ _ _ := eqToIso Relation.comp_assoc
  leftUnitor _ := eqToIso Relation.eq_comp
  rightUnitor _ := eqToIso Relation.comp_eq
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

instance : Bicategory.Strict RelObj.{u} where
  id_comp _ := Relation.eq_comp
  comp_id _ := Relation.comp_eq
  assoc _ _ _ := Relation.comp_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

-- the 1-category comes from the strict bicategory: no second instance to keep in step
example : Category.{u} RelObj.{u} := inferInstance
example (X Y : RelObj.{u}) (R S : X ⟶ Y) (h : R ≤ S) : R ⟶ S := homOfLE h
example (X Y : RelObj.{u}) (R S : X ⟶ Y) (h : R ⟶ S) : R ≤ S := leOfHom h
example (X Y : RelObj.{u}) (R S : X ⟶ Y) : X ⟶ Y := R ⊓ S
example (α β γ : Type u) (R : Rel α β) (S : Rel β γ) :
    @CategoryStruct.comp RelObj _ (.of α) (.of β) (.of γ) R S = Relation.Comp R S := rfl

-- §4 a map (simple and entire) is a left adjoint 1-cell: `f ⊣ flip f`
def mapAdj {X Y : RelObj.{u}} (f : X ⟶ Y) (entire : 𝟙 X ≤ f ≫ (flip f : Y ⟶ X))
    (simple : (flip f : Y ⟶ X) ≫ f ≤ 𝟙 Y) : Bicategory.Adjunction f (flip f : Y ⟶ X) where
  unit := homOfLE entire
  counit := homOfLE simple
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

-- Mathlib's pointwise names for the two halves
example {α β : Type u} (f : Rel α β) (h : Relator.RightUnique f) : Relation.Comp (flip f) f ≤ Eq :=
  fun _ _ ⟨_, h1, h2⟩ => h h1 h2
example {α β : Type u} (f : Rel α β) (h : Relator.LeftTotal f) : Eq ≤ Relation.Comp f (flip f) :=
  fun a _ e => e ▸ (h a).elim fun b hb => ⟨b, hb, hb⟩

end Rel.Core
end
