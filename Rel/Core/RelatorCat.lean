/-
  Rel's `Relator` and `MonoRelator` (the AOP book concept) read as Mathlib bicategory functors on `RelObj`
  (`Rel/Core/Cat.lean`): bridge defs only, the structures stay.
-/
module

public import Rel.Core.Relator
public import Rel.Core.Cat

@[expose] public section

namespace Rel.Core
open CategoryTheory

/-- A `MonoRelator` is a `PrelaxFunctor` of the bicategory of relations. -/
def MonoRelator.toPrelax (M : MonoRelator) : PrelaxFunctor RelObj.{0} RelObj.{0} where
  obj X := .of (M.F X.carrier)
  map R := M.map R
  map₂ h := homOfLE (M.map_mono (leOfHom h))
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _

/-- A `Relator` is a `StrictPseudofunctor` (hence a `Functor`, an `OplaxFunctor`, a `LaxFunctor`). -/
def Relator.toStrict (F : Relator) : StrictPseudofunctor RelObj.{0} RelObj.{0} :=
  .mk'' { F.toMonoRelator.toPrelax with
    map_id := fun X => F.map_id X.carrier
    map_comp := fun R S => (F.map_comp R S).symm
    map₂_whisker_left := fun _ _ _ _ => Subsingleton.elim _ _
    map₂_whisker_right := fun _ _ => Subsingleton.elim _ _ }

/-- Lax naturality `F(R) ≫ φ ≤ φ ≫ G(R)` of a family `φ α : F α ⟶ G α` is an `OplaxTrans` of the strict pseudofunctors; the
    inclusion is read back with `leOfHom (η.naturality R)`, and composition is Mathlib's `OplaxTrans.vcomp`. -/
def laxNat (F G : Relator) (φ : ∀ α : Type, _root_.Rel (F.F α) (G.F α))
    (h : ∀ {α β : Type} (R : _root_.Rel α β), Relation.Comp (F.map R) (φ β) ≤ Relation.Comp (φ α) (G.map R)) :
    Oplax.OplaxTrans F.toStrict.toOplax G.toStrict.toOplax where
  app X := φ X.carrier
  naturality R := homOfLE (h R)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

end Rel.Core
end
