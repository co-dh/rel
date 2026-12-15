/-
  Rel's `Relator` and `MonoRelator` (the AOP book concept) read as Mathlib bicategory functors on `RelObj`
  (`Rel/Core/Cat.lean`): bridge defs only, the structures stay.
-/
module

public import Rel.Core.Relator
public import Rel.Core.Cat
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

@[expose] public section

namespace Rel.Core
open CategoryTheory
universe u

/-- The bicategory of relations over objects `O` read by `El`: a 1-cell `X ⟶ Y` is a relation `El X ⟶ El Y` of `RelObj`
    (Mathlib's `InducedBicategory`), so a relator over `Obj` is a bicategory functor as one over `Type` is. -/
abbrev RelOver {O : Type u} (El : O → Type) := Bicategory.InducedBicategory RelObj.{0} fun o => RelObj.of (El o)

open Bicategory.InducedBicategory

/-- A `MonoRelator` is a `PrelaxFunctor` of the bicategory of relations. -/
def MonoRelator.toPrelax {O : Type u} {El : O → Type} (M : MonoRelator El) : PrelaxFunctor (RelOver El) (RelOver El) where
  obj X := M.F X
  map R := mkHom (M.map R.hom)
  map₂ h := mkHom₂ (homOfLE (M.map_mono (leOfHom h.hom)))
  map₂_id _ := hom₂_ext (Subsingleton.elim _ _)
  map₂_comp _ _ := hom₂_ext (Subsingleton.elim _ _)

/-- A `Relator` is a `StrictPseudofunctor` (hence a `Functor`, an `OplaxFunctor`, a `LaxFunctor`). -/
def Relator.toStrict {O : Type u} {El : O → Type} (F : Relator El) : StrictPseudofunctor (RelOver El) (RelOver El) :=
  .mk'' { F.toMonoRelator.toPrelax with
    map_id := fun X => hom_ext (F.map_id X)
    map_comp := fun R S => hom_ext (F.map_comp R.hom S.hom).symm
    map₂_whisker_left := fun _ _ _ _ => hom₂_ext (Subsingleton.elim _ _)
    map₂_whisker_right := fun _ _ => hom₂_ext (Subsingleton.elim _ _) }

/-- Lax naturality `F(R) ≫ φ ≤ φ ≫ G(R)` of a family `φ α : F α ⟶ G α` is an `OplaxTrans` of the strict pseudofunctors; the
    inclusion is read back with `leOfHom (η.naturality (mkHom R)).hom`, and composition is Mathlib's `OplaxTrans.vcomp`
    (nested to the right, so that its component reads `φ ≫ ψ ≫ χ`). -/
def laxNat {O : Type u} {El : O → Type} (F G : Relator El) (φ : ∀ α : O, _root_.Rel (El (F.F α)) (El (G.F α)))
    (h : ∀ {α β : O} (R : _root_.Rel (El α) (El β)), Relation.Comp (F.map R) (φ β) ≤ Relation.Comp (φ α) (G.map R)) :
    Oplax.OplaxTrans F.toStrict.toOplax G.toStrict.toOplax where
  app X := mkHom (φ X)
  naturality R := mkHom₂ (homOfLE (h R.hom))
  naturality_naturality _ := hom₂_ext (Subsingleton.elim _ _)
  naturality_id _ := hom₂_ext (Subsingleton.elim _ _)
  naturality_comp _ _ := hom₂_ext (Subsingleton.elim _ _)

/-- Whiskering of a lax naturality: `X ≫ F(R) ≫ η ≫ Y ≤ X ≫ η ≫ G(R) ≫ Y`, the naturality 2-cell of `η` whiskered by `X`
    on the left and `Y` on the right (Mathlib's `whiskerLeft` `whiskerRight`, which are `comp_mono` here). -/
theorem laxNat_whisker {O : Type u} {El : O → Type} {F G : Relator El}
    (η : Oplax.OplaxTrans F.toStrict.toOplax G.toStrict.toOplax) {U V : Type} {a b : O} (X : _root_.Rel U (El (F.F a)))
    (R : _root_.Rel (El a) (El b)) (Y : _root_.Rel (El (G.F b)) V) :
    Relation.Comp X (Relation.Comp (F.map R) (Relation.Comp (η.app b).hom Y)) ≤
      Relation.Comp X (Relation.Comp (η.app a).hom (Relation.Comp (G.map R) Y)) := by
  rintro u v ⟨x, hx, y, hy, z, hz, hv⟩
  obtain ⟨m, hm, hm'⟩ := leOfHom (η.naturality (mkHom R)).hom x z ⟨y, hy, hz⟩
  exact ⟨x, hx, m, hm, z, hm', hv⟩

end Rel.Core
end
