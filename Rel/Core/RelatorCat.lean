/-
  Rel's `Relator` and `MonoRelator` (the AOP book concept) read as Mathlib bicategory functors on `RelObj`
  (`Rel/Core/Cat.lean`): bridge defs only, the structures stay.
-/
module

public import Rel.Core.Relator
public import Rel.Core.Cat
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Rel.Core.Step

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

/-! ### Laws every relator has (B&dM 5.1, 9.1), calcs over the `Relator` fields -/

section Laws
open scoped Rel.Core.Rel
namespace Relator
variable {O : Type u} {El : O → Type} (F : Relator El)

/-- A relator preserves entire arrows (B&dM 5.1): `𝟙 ≤ f f° ⟹ 𝟙 ≤ F(f) F(f)°`; `F(𝟙) = 𝟙`, monotone, `F` keeps
    composition and converse. -/
theorem map_entire {α β : O} {f : Rel (El α) (El β)} (hE : @Eq (El α) ≤ f ≫ f°) :
    @Eq (El (F.F α)) ≤ F.map f ≫ (F.map f)° :=
  calc @Eq (El (F.F α)) = F.map (@Eq (El α)) := by rel_step [] (Relator.map_id F α)
    _ ≤ F.map (f ≫ f°) := by rel_step [] hE
    _ = F.map f ≫ F.map f° := by rel_step [] (Relator.map_comp F f f°)
    _ = F.map f ≫ (F.map f)° := by rel_step [] (Relator.map_recip F f)

/-- A relator preserves simple arrows (B&dM 5.1): `f° f ≤ 𝟙 ⟹ F(f)° F(f) ≤ 𝟙`, the steps of `map_entire` reversed. -/
theorem map_simple {α β : O} {f : Rel (El α) (El β)} (hS : f° ≫ f ≤ @Eq (El β)) :
    (F.map f)° ≫ F.map f ≤ @Eq (El (F.F β)) :=
  calc (F.map f)° ≫ F.map f = F.map f° ≫ F.map f := by rel_step [] (Relator.map_recip F f)
    _ = F.map (f° ≫ f) := by rel_step [] (Relator.map_comp F f° f)
    _ ≤ F.map (@Eq (El β)) := by rel_step [] hS
    _ = @Eq (El (F.F β)) := by rel_step [] (Relator.map_id F β)

/-- `h° F(R°) h ≤ R°` for a simple `h` monotonic on `R` (`F(R) h ≤ h R`), B&dM 9.1 (freyd `AOP/A9_1`
    `recip_conj_le_of_pres`): `F` keeps converse, monotonicity conversed, then `h° h ≤ 𝟙`. -/
theorem recip_conj_le_of_pres {β : O} {h : Rel (El (F.F β)) (El β)} {R : Rel (El β) (El β)}
    (hp : F.map R ≫ h ≤ h ≫ R) (hs : h° ≫ h ≤ @Eq (El β)) : h° ≫ F.map R° ≫ h ≤ R° :=
  calc h° ≫ F.map R° ≫ h = (F.map R ≫ h)° ≫ h := by rel_step [] (Relator.map_recip F R)
    _ ≤ (h ≫ R)° ≫ h := by rel_step [] hp
    _ ≤ R° ≫ @Eq (El β) := by rel_step [] hs
    _ = R° := by rel_step [] rfl

/-- Converse of a hylomorphism's fixed-point inequation, whiskered by `W`: `H ≤ T° F(H) h ⟹ H° W ≤ h° F(H°) T W`
    (B&dM Theorem 10.1 (ii), first step; freyd `AOP/A9_1` `recip_of_fixed`): the fixed point conversed, `F` keeps
    converse. -/
theorem recip_of_fixed {α β : O} {T : Rel (El (F.F α)) (El α)} {h : Rel (El (F.F β)) (El β)} {H : Rel (El α) (El β)}
    (hfix : H ≤ T° ≫ F.map H ≫ h) {X : Type} (W : Rel (El α) X) : H° ≫ W ≤ h° ≫ F.map H° ≫ T ≫ W :=
  calc H° ≫ W ≤ (T° ≫ F.map H ≫ h)° ≫ W := by rel_step [] hfix
    _ = h° ≫ F.map H° ≫ T ≫ W := by rel_step [] (Relator.map_recip F H)

/-- Converse of the greedy (thin) condition, whiskered by `W`: `Q' F(H) h ≤ F(H) h Q ⟹ h° F(H°) Q'° W ≤ Q° h° F(H°) W`
    (B&dM Theorem 10.1 (ii), fourth step; freyd `AOP/A9_1` `recip_thin_condition`): `F` keeps converse, the condition
    conversed, `F` keeps converse back. -/
theorem recip_thin_condition {α β : O} {h : Rel (El (F.F β)) (El β)} {H : Rel (El α) (El β)}
    {Q' : Rel (El (F.F α)) (El (F.F α))} {Q : Rel (El β) (El β)} (hc : Q' ≫ F.map H ≫ h ≤ F.map H ≫ h ≫ Q) {X : Type}
    (W : Rel (El (F.F α)) X) : h° ≫ F.map H° ≫ Q'° ≫ W ≤ Q° ≫ h° ≫ F.map H° ≫ W :=
  calc h° ≫ F.map H° ≫ Q'° ≫ W = (Q' ≫ F.map H ≫ h)° ≫ W := by rel_step [] (Relator.map_recip F H)
    _ ≤ (F.map H ≫ h ≫ Q)° ≫ W := by rel_step [] hc
    _ = Q° ≫ h° ≫ F.map H° ≫ W := by rel_step [] (Relator.map_recip F H)

/-- **dp-cost** step (companion 09-dynamic, B&dM p.222; freyd `AOP/A9_1` `recip_lax_hom`): `F(cost°) h ≤ k cost°` for a
    map `cost` with `h cost = F(cost) k`: `cost` entire, the homomorphism, then `F(cost)` simple. -/
theorem recip_lax_hom {α γ : O} {h : Rel (El (F.F α)) (El α)} {cost : Rel (El α) (El γ)} {k : Rel (El (F.F γ)) (El γ)}
    (hE : @Eq (El α) ≤ cost ≫ cost°) (hS : cost° ≫ cost ≤ @Eq (El γ)) (hch : h ≫ cost = F.map cost ≫ k) :
    F.map cost° ≫ h ≤ k ≫ cost° :=
  calc F.map cost° ≫ h = F.map cost° ≫ h ≫ @Eq (El α) := by rel_step [] rfl
    _ ≤ F.map cost° ≫ h ≫ cost ≫ cost° := by rel_step [] hE
    _ = F.map cost° ≫ F.map cost ≫ k ≫ cost° := by rel_step [] hch
    _ = (F.map cost)° ≫ F.map cost ≫ k ≫ cost° := by rel_step [] (Relator.map_recip F cost)
    _ ≤ @Eq (El (F.F γ)) ≫ k ≫ cost° := by rel_step [] (map_simple F hS)
    _ = k ≫ cost° := by rel_step [] rfl

/-- **dp-cost**, **Proposition 9.2** (companion 09-dynamic, B&dM p.222; instance table **dp-conditions**; freyd
    `AOP/A9_1` `pres_of_cost`): a map `cost` with `h cost = F(cost) k` and `k` monotonic on `S` make `h` monotonic on
    `cost S cost°`: `F` keeps composition, `recip_lax_hom`, `k` monotonic, the homomorphism read back. -/
theorem pres_of_cost {α γ : O} {h : Rel (El (F.F α)) (El α)} {cost : Rel (El α) (El γ)} {k : Rel (El (F.F γ)) (El γ)}
    {S : Rel (El γ) (El γ)} (hE : @Eq (El α) ≤ cost ≫ cost°) (hS : cost° ≫ cost ≤ @Eq (El γ))
    (hch : h ≫ cost = F.map cost ≫ k) (hk : F.map S ≫ k ≤ k ≫ S) :
    F.map (cost ≫ S ≫ cost°) ≫ h ≤ h ≫ cost ≫ S ≫ cost° :=
  calc F.map (cost ≫ S ≫ cost°) ≫ h = F.map cost ≫ F.map (S ≫ cost°) ≫ h := by
        rel_step [] (Relator.map_comp F cost (S ≫ cost°))
    _ = F.map cost ≫ F.map S ≫ F.map cost° ≫ h := by rel_step [] (Relator.map_comp F S cost°)
    _ ≤ F.map cost ≫ F.map S ≫ k ≫ cost° := by rel_step [] (recip_lax_hom F hE hS hch)
    _ ≤ F.map cost ≫ k ≫ S ≫ cost° := by rel_step [] hk
    _ = h ≫ cost ≫ S ≫ cost° := by rel_step [] hch

end Relator
end Laws

end Rel.Core
end
