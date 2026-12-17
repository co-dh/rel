module

public import Rel.Core.Cat
public import Rel.Core.Div
public import Rel.Core.Relator
public import Rel.Core.Step

@[expose] public section

/-! # Allegories (B&dM ch. 4, Freyd §2.1): the axioms as structures, `Core.Rel` their one instance

A law of the allegory is proved once, by a calc over the fields, in the section of the structure it belongs to; the
set model `RelObj` proves only the fields, pointwise. The specialisations at the end restate a derived law on the
root `Rel α β`, because `rw`, `gcongr` and `rel_step` match `Relation.Comp` there, not `CategoryStruct.comp`.
Why not Mathlib: it has no allegory; its `Bicategory` (`Rel/Core/Cat.lean`) gives the category and the 2-cells `≤`. -/

namespace Rel.Core
open CategoryTheory
universe v u

/-- An allegory (B&dM 4.1): a category whose hom-sets are meet-semilattices, with a converse `°` that is a monotone
    involution reversing composition, and the modular law. -/
class Allegory (C : Type u) [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] where
  recip {X Y : C} : (X ⟶ Y) → (Y ⟶ X)
  recip_recip {X Y : C} (R : X ⟶ Y) : recip (recip R) = R
  recip_comp {X Y Z : C} (R : X ⟶ Y) (S : Y ⟶ Z) : recip (R ≫ S) = recip S ≫ recip R
  recip_mono {X Y : C} {R S : X ⟶ Y} : R ≤ S → recip R ≤ recip S
  comp_mono {X Y Z : C} {R R' : X ⟶ Y} {S S' : Y ⟶ Z} : R ≤ R' → S ≤ S' → R ≫ S ≤ R' ≫ S'
  modular {X Y Z : C} (R : X ⟶ Y) (S : Y ⟶ Z) (T : X ⟶ Z) : (R ≫ S) ⊓ T ≤ (R ⊓ (T ≫ recip S)) ≫ S

/-- A distributive allegory (B&dM 4.1, Freyd §2.2): an allegory whose hom-sets are lattices with a least element `⊥`,
    where composition distributes over `⊔` on both sides and `⊥` is a zero. -/
class DistributiveAllegory (C : Type u) [Category.{v} C] [∀ X Y : C, DistribLattice (X ⟶ Y)]
    [∀ X Y : C, OrderBot (X ⟶ Y)] extends Allegory C where
  comp_sup {X Y Z : C} (R : X ⟶ Y) (S T : Y ⟶ Z) : R ≫ (S ⊔ T) = R ≫ S ⊔ R ≫ T
  sup_comp {X Y Z : C} (R S : X ⟶ Y) (T : Y ⟶ Z) : (R ⊔ S) ≫ T = R ≫ T ⊔ S ≫ T
  comp_bot {X Y Z : C} (R : X ⟶ Y) : R ≫ (⊥ : Y ⟶ Z) = ⊥
  bot_comp {X Y Z : C} (S : Y ⟶ Z) : (⊥ : X ⟶ Y) ≫ S = ⊥

/-- A division allegory (B&dM 4.5): `(· ≫ S) ⊣ (· / S)` and `(R ≫ ·) ⊣ (R \\ ·)`. -/
class DivisionAllegory (C : Type u) [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] extends Allegory C where
  rdiv {X Y Z : C} : (X ⟶ Z) → (Y ⟶ Z) → (X ⟶ Y)
  ldiv {X Y Z : C} : (X ⟶ Y) → (X ⟶ Z) → (Y ⟶ Z)
  galois_rdiv {X Y Z : C} (S : Y ⟶ Z) : GaloisConnection (fun R : X ⟶ Y => R ≫ S) (rdiv · S)
  galois_ldiv {X Y Z : C} (R : X ⟶ Y) : GaloisConnection (fun S : Y ⟶ Z => R ≫ S) (ldiv R)

/-- A power allegory (B&dM 4.6): a power object `P Y` with membership `∋ : P Y ⟶ Y`, and the power transpose `Λ R`, the
    one map `f` (entire `𝟙 ≤ f f°`, simple `f° f ≤ 𝟙`) with `f ∋ = R`. Distributive and division (Freyd §2.4), because
    `est` reads `⊔` and `/`; the two parents share one `Allegory`. -/
class PowerAllegory (C : Type u) [Category.{v} C] [∀ X Y : C, DistribLattice (X ⟶ Y)]
    [∀ X Y : C, OrderBot (X ⟶ Y)] extends DistributiveAllegory C, DivisionAllegory C where
  P : C → C
  mem (Y : C) : P Y ⟶ Y
  lam {X Y : C} : (X ⟶ Y) → (X ⟶ P Y)
  lam_entire {X Y : C} (R : X ⟶ Y) : 𝟙 X ≤ lam R ≫ recip (lam R)
  lam_simple {X Y : C} (R : X ⟶ Y) : recip (lam R) ≫ lam R ≤ 𝟙 (P Y)
  /-- Cancellation (B&dM 4.6, Freyd §2.41): `Λ R ∋ = R`, the `⇒` half of the universal property at `f = Λ R`. -/
  Λ_eps_eq {X Y : C} (R : X ⟶ Y) : lam R ≫ mem Y = R
  /-- Reflection (B&dM 4.6): a map `f` is `Λ(f ∋)`, the `⇐` half at `R = f ∋`; the two halves are the `↔`. -/
  eq_lam {X Y : C} {f : X ⟶ P Y} (hE : 𝟙 X ≤ f ≫ recip f) (hS : recip f ≫ f ≤ 𝟙 (P Y)) : f = lam (f ≫ mem Y)

namespace Allegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [Allegory C] {X Y Z : C}

scoped postfix:max "°" => Allegory.recip

-- the converse pushed inward and `≫`, `°` as congruences, as `rel_step` reads them on the root `Rel`
attribute [rel_recip] recip_comp recip_recip
attribute [gcongr] comp_mono recip_mono

/-- `𝟙° = 𝟙`. -/
@[rel_recip] theorem recip_id : (𝟙 X)° = 𝟙 X :=
  calc (𝟙 X)° = ((𝟙 X)° ≫ 𝟙 X)° := by rel_step [] (recip_comp (𝟙 X)° (𝟙 X))
    _ = 𝟙 X := by rel_step [] rfl

/-- Entire relations compose: `𝟙 ≤ f f° = f 𝟙 f° ≤ f (g g°) f°`. -/
theorem entire_comp {Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : 𝟙 X ≤ f ≫ f°) (hg : 𝟙 Y ≤ g ≫ g°) :
    𝟙 X ≤ (f ≫ g) ≫ (f ≫ g)° :=
  calc 𝟙 X ≤ f ≫ f° := hf
    _ = f ≫ 𝟙 Y ≫ f° := by rel_step [] rfl
    _ ≤ f ≫ (g ≫ g°) ≫ f° := comp_mono (le_refl f) (comp_mono hg (le_refl f°))
    _ = (f ≫ g) ≫ (f ≫ g)° := by rel_step [] rfl

/-- Simple relations compose: `(f g)° f g = g° (f° f) g ≤ g° g ≤ 𝟙`. -/
theorem simple_comp {Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f° ≫ f ≤ 𝟙 Y) (hg : g° ≫ g ≤ 𝟙 Z) : (f ≫ g)° ≫ f ≫ g ≤ 𝟙 Z :=
  calc (f ≫ g)° ≫ f ≫ g = g° ≫ (f° ≫ f) ≫ g := by rel_step [] rfl
    _ ≤ g° ≫ g := by rel_step [] hf
    _ ≤ 𝟙 Z := hg

/-- `R° ⊓ S° ≤ (R ⊓ S)°`: `R° ⊓ S° = (R° ⊓ S°)°°`, and `(R° ⊓ S°)° ≤ R°° ⊓ S°°` as `°` is monotone. -/
theorem recip_inf_ge (R S : X ⟶ Y) : R° ⊓ S° ≤ (R ⊓ S)° :=
  calc R° ⊓ S° = (R° ⊓ S°)°° := by rel_step [] rfl
    _ ≤ (R°° ⊓ S°°)° := recip_mono (le_inf (recip_mono inf_le_left) (recip_mono inf_le_right))
    _ = (R ⊓ S)° := by rel_step [] rfl

/-- `(R ⊓ S)° = R° ⊓ S°`: `≤` as `°` is monotone, `≥` is `recip_inf_ge`. -/
theorem recip_inf (R S : X ⟶ Y) : (R ⊓ S)° = R° ⊓ S° :=
  calc (R ⊓ S)° = (R ⊓ S)° ⊓ (R° ⊓ S°) :=
        by rel_step [] (inf_of_le_left (le_inf (recip_mono (inf_le_left (a := R) (b := S)))
          (recip_mono (inf_le_right (a := R) (b := S)))))
    _ = R° ⊓ S° := inf_of_le_right (recip_inf_ge R S)

/-- The modular law, mirrored: `R S ⊓ T ≤ R (S ⊓ R° T)` (the converse of `modular` at `S°`, `R°`, `T°`). -/
theorem modular' (R : X ⟶ Y) (S : Y ⟶ Z) (T : X ⟶ Z) : (R ≫ S) ⊓ T ≤ R ≫ (S ⊓ (R° ≫ T)) :=
  calc (R ≫ S) ⊓ T = ((S° ≫ R°) ⊓ T°)° := by rel_step [] (recip_inf (S° ≫ R°) T°)
    _ ≤ ((S° ⊓ (T° ≫ R°°)) ≫ R°)° := recip_mono (modular S° R° T°)
    _ = R ≫ (S ⊓ (R° ≫ T)) := by rel_step [] (recip_inf S° (T° ≫ R°°))

/-- The domain `dom R = 𝟙 ⊓ R R°` (B&dM 4.2, Freyd §2.13). -/
def dom (R : X ⟶ Y) : X ⟶ X := 𝟙 X ⊓ (R ≫ R°)

/-- `𝟙 ⊓ R T ≤ dom R` for any `T`: below `𝟙`, and by `modular'` below `R R°`. -/
theorem id_inf_comp_le_dom (R : X ⟶ Y) (T : Y ⟶ X) : 𝟙 X ⊓ (R ≫ T) ≤ dom R :=
  calc 𝟙 X ⊓ (R ≫ T) ≤ 𝟙 X ⊓ ((R ≫ T) ⊓ 𝟙 X) := le_inf inf_le_left (le_of_eq (inf_comm _ _))
    _ ≤ 𝟙 X ⊓ (R ≫ (T ⊓ (R° ≫ 𝟙 X))) := inf_le_inf_left _ (modular' _ _ _)
    _ ≤ dom R := by rel_step [dom] (inf_le_right (a := T) (b := R°))

/-- `dom (R S) ≤ dom R`: `id_inf_comp_le_dom` at `T = S (R S)°`. -/
theorem dom_comp_le (R : X ⟶ Y) (S : Y ⟶ Z) : dom (R ≫ S) ≤ dom R :=
  calc dom (R ≫ S) = 𝟙 X ⊓ (R ≫ (S ≫ (R ≫ S)°)) := by rel_step [dom] rfl
    _ ≤ dom R := id_inf_comp_le_dom _ _

/-- Composition subdistributes over meets: `R (S ⊓ T) ≤ R S ⊓ R T`, as composition is monotone. -/
theorem comp_inf_le (R : X ⟶ Y) (S T : Y ⟶ Z) : R ≫ (S ⊓ T) ≤ (R ≫ S) ⊓ (R ≫ T) :=
  calc R ≫ (S ⊓ T) ≤ (R ≫ S) ⊓ (R ≫ (S ⊓ T)) := le_inf (comp_mono le_rfl inf_le_left) le_rfl
    _ ≤ (R ≫ S) ⊓ (R ≫ T) := inf_le_inf_left _ (comp_mono le_rfl inf_le_right)

/-- Composition subdistributes over meets on the right: `(R ⊓ S) T ≤ R T ⊓ S T`, the mirror of `comp_inf_le`. -/
theorem inf_comp_le (R S : X ⟶ Y) (T : Y ⟶ Z) : (R ⊓ S) ≫ T ≤ (R ≫ T) ⊓ (S ≫ T) :=
  calc (R ⊓ S) ≫ T ≤ (R ≫ T) ⊓ ((R ⊓ S) ≫ T) := le_inf (comp_mono inf_le_left le_rfl) le_rfl
    _ ≤ (R ≫ T) ⊓ (S ≫ T) := inf_le_inf_left _ (comp_mono inf_le_right le_rfl)

/-- `dom` is monotone: `R ≤ S ⟹ dom R ≤ dom S`, as `R R°` is monotone in `R`. -/
theorem dom_mono {R S : X ⟶ Y} (h : R ≤ S) : dom R ≤ dom S :=
  calc dom R ≤ 𝟙 X ⊓ (S ≫ R°) := inf_le_inf_left _ (comp_mono h le_rfl)
    _ ≤ dom S := inf_le_inf_left _ (comp_mono le_rfl (recip_mono h))

/-- `dom R R = R`: `≤` is `dom R ≤ 𝟙`, `≥` the modular law at `𝟙`, `R`, `R`. -/
theorem dom_comp_self (R : X ⟶ Y) : dom R ≫ R = R :=
  calc dom R ≫ R = (dom R ≫ R) ⊓ R :=
        by rel_step [dom] (inf_of_le_left (comp_mono (inf_le_left (a := 𝟙 X) (b := R ≫ R°)) (le_refl R)))
    _ = (dom R ≫ R) ⊓ ((𝟙 X ≫ R) ⊓ R) := by rel_step [] (inf_idem R)
    _ = (𝟙 X ≫ R) ⊓ R := inf_of_le_right (modular (𝟙 X) R R)
    _ = R := by rel_step [] (inf_idem R)


/-- `W n ≤ m R ⟹ dom(W°) n ≤ n R° R` (freyd `powerRel_inl_thinRel`, B&dM Ex 9.5): `dom(W°) n ≤ W° W n ⊓ n ≤ W° m R ⊓ n`, then
    the modular law. -/
theorem dom_recip_comp_le {A B X' Y' : C} {W : A ⟶ B} {m : A ⟶ X'} {n : B ⟶ Y'} {R : X' ⟶ Y'} (h : W ≫ n ≤ m ≫ R) :
    dom W° ≫ n ≤ n ≫ R° ≫ R :=
  calc dom W° ≫ n = dom W° ≫ n ⊓ n := by
        rel_step [dom] (inf_of_le_left (comp_mono (inf_le_left (a := 𝟙 B) (b := W° ≫ W°°)) (le_refl n)))
    _ ≤ (W° ≫ W) ≫ n ⊓ n := by rel_step [dom] (inf_le_right (a := 𝟙 B) (b := W° ≫ W°°))
    _ ≤ W° ≫ m ≫ R ⊓ n := by rel_step [] h
    _ ≤ (W° ≫ m ⊓ n ≫ R°) ≫ R := by rel_step [] (modular (W° ≫ m) R n)
    _ ≤ n ≫ R° ≫ R := by rel_step [] (inf_le_right (a := W° ≫ m) (b := n ≫ R°))

/-- An `R` above `𝟙` is entire: `𝟙 ≤ R ⟹ dom R = 𝟙`. -/
theorem dom_eq_id_of_id_le {R : X ⟶ X} (h : 𝟙 X ≤ R) : dom R = 𝟙 X :=
  calc dom R = 𝟙 X ⊓ (R ≫ R°) := by rel_step [dom] rfl
    _ = 𝟙 X := by rel_step [] (inf_of_le_left (comp_mono h (recip_mono h)))

/-- `dom (R dom S) ≤ dom (R S)`: `dom S ≤ S S°` and `(dom S)° ≤ 𝟙`. -/
theorem dom_comp_dom_le (R : X ⟶ Y) (S : Y ⟶ Z) : dom (R ≫ dom S) ≤ dom (R ≫ S) :=
  calc dom (R ≫ dom S) = 𝟙 X ⊓ (R ≫ dom S ≫ (dom S)° ≫ R°) := by rel_step [dom] rfl
    _ ≤ 𝟙 X ⊓ (R ≫ (S ≫ S°) ≫ 𝟙 Y ≫ R°) := inf_le_inf_left _ (comp_mono le_rfl (comp_mono inf_le_right
        (comp_mono (le_trans (recip_mono inf_le_left) (le_of_eq recip_id)) le_rfl)))
    _ = dom (R ≫ S) := by rel_step [dom] rfl

/-- `dom (R S) ≤ dom (R dom S)`: `S = dom S S`, then `dom_comp_le`. -/
theorem dom_comp_dom_ge (R : X ⟶ Y) (S : Y ⟶ Z) : dom (R ≫ S) ≤ dom (R ≫ dom S) :=
  calc dom (R ≫ S) = dom ((R ≫ dom S) ≫ S) := by rel_step [] (dom_comp_self S)
    _ ≤ dom (R ≫ dom S) := dom_comp_le _ _

/-- Locality: `dom (R dom S) = dom (R S)`; `≥` is `dom_comp_le` at `R dom S`, `S`, `≤` bounds `dom S` by `S S°` and `𝟙`. -/
theorem dom_comp_dom (R : X ⟶ Y) (S : Y ⟶ Z) : dom (R ≫ dom S) = dom (R ≫ S) :=
  calc dom (R ≫ dom S) = dom (R ≫ dom S) ⊓ dom (R ≫ S) := by rel_step [] (inf_of_le_left (dom_comp_dom_le R S))
    _ = dom (R ≫ S) := inf_of_le_right (dom_comp_dom_ge R S)

/-- A domain moves past `S` as the domain of `S° R`: `dom R S ≤ S dom (S° R)`; `dom R ≤ 𝟙 ⊓ R R°` under `S`,
    then the modular law at `S`, `𝟙`, `R R° S`. -/
theorem dom_comp_le_comp_dom (R : X ⟶ Y) (S : X ⟶ Z) : dom R ≫ S ≤ S ≫ dom (S° ≫ R) :=
  calc dom R ≫ S ≤ (𝟙 X ≫ S) ⊓ ((R ≫ R°) ≫ S) := le_inf (comp_mono inf_le_left le_rfl) (comp_mono inf_le_right le_rfl)
    _ = (S ≫ 𝟙 Z) ⊓ (R ≫ R° ≫ S) := by rel_step [] rfl
    _ ≤ S ≫ (𝟙 Z ⊓ (S° ≫ R ≫ R° ≫ S)) := modular' _ _ _
    _ = S ≫ dom (S° ≫ R) := by rel_step [dom] rfl

/-- `dom R` commutes with `S` when `S° R ⊑ R T`: the domain law, then `dom (S° R) ⊑ dom (R T) ⊑ dom R`. -/
theorem dom_comp_le_comp_dom_of {R : X ⟶ Y} {S : X ⟶ X} {T : Y ⟶ Y} (h : S° ≫ R ≤ R ≫ T) : dom R ≫ S ≤ S ≫ dom R :=
  calc dom R ≫ S ≤ S ≫ dom (S° ≫ R) := dom_comp_le_comp_dom R S
    _ ≤ S ≫ dom (R ≫ T) := comp_mono le_rfl (dom_mono h)
    _ ≤ S ≫ dom R := comp_mono le_rfl (dom_comp_le R T)

/-- An entire `S` (`dom S = 𝟙`) keeps the domain: `dom (R S) = dom R`, locality at `dom S = 𝟙`. -/
theorem dom_comp_entire (R : X ⟶ Y) {S : Y ⟶ Z} (hS : dom S = 𝟙 Y) : dom (R ≫ S) = dom R :=
  calc dom (R ≫ S) = dom (R ≫ dom S) := by rel_step [] (dom_comp_dom R S)
    _ = dom R := by rel_step [] hS

/-- A simple `R` whose composite `R S` is entire lands in `dom S`: `R ⊑ R dom(S)` (Freyd §2.13); the domain moves past
    `R` as `dom (R° R S)` (`dom_comp_le_comp_dom`), and `R° R ⊑ 𝟙`. -/
theorem le_comp_dom {R : X ⟶ Y} (S : Y ⟶ Z) (hs : R° ≫ R ≤ 𝟙 Y) (h : dom (R ≫ S) = 𝟙 X) : R ≤ R ≫ dom S :=
  calc R = dom (R ≫ S) ≫ R := by rel_step [] h
    _ ≤ R ≫ dom (R° ≫ R ≫ S) := dom_comp_le_comp_dom _ _
    _ ≤ R ≫ dom S := by rel_step [] (dom_mono (comp_mono hs (le_refl S)))

/-- A coreflexive is below its square: `C ≤ 𝟙 ⟹ C ≤ C C`; `C = dom C C` with `dom C ≤ C C° ≤ C`. -/
theorem corefl_le_comp_self {C : X ⟶ X} (h : C ≤ 𝟙 X) : C ≤ C ≫ C :=
  calc C = dom C ≫ C := by rel_step [] (dom_comp_self C)
    _ ≤ (C ≫ C°) ≫ C := comp_mono inf_le_right le_rfl
    _ ≤ C ≫ C := by rel_step [] (recip_mono h)

/-- A coreflexive is idempotent: `C ≤ 𝟙 ⟹ C C = C`; `≤` is `C ≤ 𝟙`, `≥` is `corefl_le_comp_self`. -/
@[reassoc]
theorem corefl_comp_self {C : X ⟶ X} (h : C ≤ 𝟙 X) : C ≫ C = C :=
  calc C ≫ C = (C ≫ C) ⊓ C := by rel_step [] (inf_of_le_left (comp_mono (le_refl C) h))
    _ = C := inf_of_le_right (corefl_le_comp_self h)

/-- A coreflexive shrinks what it precedes (B&dM Ex 7.41, the branches `U`, `V` of a partition):
    `C ≤ 𝟙 ⟹ C T ≤ 𝟙 T = T`. -/
theorem corefl_comp_le {C : X ⟶ X} (h : C ≤ 𝟙 X) (T : X ⟶ Z) : C ≫ T ≤ T :=
  calc C ≫ T ≤ 𝟙 X ≫ T := by rel_step [] h
    _ = T := by rel_step [] rfl

/-- Two coreflexives compose below their meet (B&dM Ex 7.41, `U ⊓ V = ⊥` gives `U V = ⊥`):
    `C D ≤ C D ⊓ C 𝟙 ≤ 𝟙 D ⊓ C`. -/
theorem corefl_comp_corefl_le_inf {C D : X ⟶ X} (hC : C ≤ 𝟙 X) (hD : D ≤ 𝟙 X) : C ≫ D ≤ C ⊓ D :=
  calc C ≫ D = C ≫ D ⊓ C ≫ D := by rel_step [] (inf_idem (C ≫ D))
    _ ≤ C ≫ D ⊓ C := by rel_step [] (inf_le_inf_left (C ≫ D) (comp_mono (le_refl C) hD))
    _ ≤ D ⊓ C := by rel_step [] (corefl_comp_le hC D)
    _ = C ⊓ D := by rel_step [] (inf_comm D C)

/-- A coreflexive is below its converse: `C ≤ 𝟙 ⟹ C ≤ C°`; `C = dom C C ≤ (C C°) C`, then `C ≤ 𝟙` twice. -/
theorem corefl_le_recip {C : X ⟶ X} (h : C ≤ 𝟙 X) : C ≤ C° :=
  calc C = dom C ≫ C := by rel_step [] (dom_comp_self C)
    _ ≤ (C ≫ C°) ≫ C := comp_mono inf_le_right le_rfl
    _ ≤ (𝟙 X ≫ C°) ≫ 𝟙 X := comp_mono (comp_mono h le_rfl) h
    _ = C° := by rel_step [] rfl

/-- A coreflexive is its own converse: `C ≤ 𝟙 ⟹ C° = C`; `C ≤ C°` is `corefl_le_recip`, `C° ≤ C` its converse. -/
theorem corefl_recip {C : X ⟶ X} (h : C ≤ 𝟙 X) : C° = C :=
  calc C° = C° ⊓ C := by rel_step [] (inf_of_le_left (recip_mono (corefl_le_recip h)))
    _ = C := inf_of_le_right (corefl_le_recip h)

/-- A relation below `S D`, `D` coreflexive, ends in `D`: `K ≤ S D ⟹ K ≤ K D`; the modular law, then `D° D = D`. -/
theorem le_comp_corefl {K S : X ⟶ Z} {D : Z ⟶ Z} (hD : D ≤ 𝟙 Z) (h : K ≤ S ≫ D) : K ≤ K ≫ D :=
  calc K = K ⊓ K := by rel_step [] (inf_idem K)
    _ ≤ (S ≫ D) ⊓ K := inf_le_inf h le_rfl
    _ ≤ (S ⊓ (K ≫ D°)) ≫ D := modular S D K
    _ ≤ (K ≫ D°) ≫ D := comp_mono inf_le_right le_rfl
    _ = (K ≫ D) ≫ D := by rel_step [] (corefl_recip hD)
    _ = K ≫ D := by rel_step [] (corefl_comp_self hD)

/-- The domain through a coreflexive: `C ≤ 𝟙 ⟹ dom (R C) = 𝟙 ⊓ R C R°`; `(R C)° = C° R° = C R°`, then `C C = C`. -/
theorem dom_comp_corefl (R : X ⟶ Y) {C : Y ⟶ Y} (h : C ≤ 𝟙 Y) : dom (R ≫ C) = 𝟙 X ⊓ R ≫ C ≫ R° :=
  calc dom (R ≫ C) = 𝟙 X ⊓ R ≫ C ≫ C° ≫ R° := by rel_step [dom] (recip_comp R C)
    _ = 𝟙 X ⊓ R ≫ C ≫ C ≫ R° := by rel_step [] (corefl_recip h)
    _ = 𝟙 X ⊓ R ≫ C ≫ R° := by rel_step [] (corefl_comp_self h)

/-- The converse of a commutation `P S ≤ S P` with `P` coreflexive and `S° = S`: `S P = S° P° = (P S)° ≤ (S P)° = P S`. -/
theorem corefl_comp_ge_of_le {P S : X ⟶ X} (hP : P ≤ 𝟙 X) (hS : S° = S) (h : P ≫ S ≤ S ≫ P) : S ≫ P ≤ P ≫ S :=
  calc S ≫ P = S° ≫ P := by rel_step [] hS
    _ = S° ≫ P° := by rel_step [] (corefl_recip hP)
    _ ≤ P° ≫ S° := by rel_step [] (recip_mono h)
    _ = P ≫ S° := by rel_step [] (corefl_recip hP)
    _ = P ≫ S := by rel_step [] hS

/-- A coreflexive `P` below a self-converse `S`'s commutation commutes with it: `(P S)° = S P`. -/
theorem corefl_comp_eq_of_le {P S : X ⟶ X} (hP : P ≤ 𝟙 X) (hS : S° = S) (h : P ≫ S ≤ S ≫ P) : P ≫ S = S ≫ P :=
  calc P ≫ S = (P ≫ S) ⊓ (S ≫ P) := by rel_step [] (inf_of_le_left h)
    _ = S ≫ P := inf_of_le_right (corefl_comp_ge_of_le hP hS h)

/-- Two coreflexives that commute with `S` commute as their meet: `A ⊓ B = (A ⊓ B)(A ⊓ B) ⊑ A B ⊑ A ⊓ B`. -/
theorem corefl_inf_comp_le {A B : X ⟶ X} {S : X ⟶ X} (hA : A ≤ 𝟙 X) (hB : B ≤ 𝟙 X) (hAS : A ≫ S ≤ S ≫ A)
    (hBS : B ≫ S ≤ S ≫ B) : (A ⊓ B) ≫ S ≤ S ≫ (A ⊓ B) :=
  calc (A ⊓ B) ≫ S = ((A ⊓ B) ≫ (A ⊓ B)) ≫ S := by rel_step [] (corefl_comp_self (le_trans (inf_le_left (a := A) (b := B)) hA))
    _ ≤ (A ≫ B) ≫ S := comp_mono (comp_mono inf_le_left inf_le_right) le_rfl
    _ ≤ A ≫ S ≫ B := by rel_step [] hBS
    _ ≤ S ≫ A ≫ B := by rel_step [] hAS
    _ = S ≫ (A ≫ B ⊓ A ≫ B) := by rel_step [] (inf_idem (A ≫ B))
    _ ≤ S ≫ (A ≫ 𝟙 X ⊓ 𝟙 X ≫ B) := comp_mono le_rfl (inf_le_inf (comp_mono le_rfl hB) (comp_mono hA le_rfl))
    _ = S ≫ (A ⊓ B) := by rel_step [] rfl


/-- Below `𝟙`, `C T C` is at most the coreflexive `C`: `C ≤ 𝟙 ⟹ 𝟙 ⊓ C T C ≤ C`, by the modular law. -/
theorem id_inf_corefl_comp_le {C : X ⟶ X} (hC : C ≤ 𝟙 X) (T : X ⟶ X) : 𝟙 X ⊓ (C ≫ T ≫ C) ≤ C :=
  calc 𝟙 X ⊓ (C ≫ T ≫ C) ≤ (C ≫ T ≫ C) ⊓ 𝟙 X := le_of_eq (inf_comm _ _)
    _ ≤ C ≫ ((T ≫ C) ⊓ (C° ≫ 𝟙 X)) := modular' _ _ _
    _ ≤ C ≫ (C° ≫ 𝟙 X) := comp_mono le_rfl inf_le_right
    _ ≤ C := by rel_step [] (recip_mono hC)

/-- A coreflexive `C` is below `𝟙 ⊓ C T C` for `𝟙 ≤ T`: `C ≤ C C = C 𝟙 C ≤ C T C`. -/
theorem le_id_inf_corefl_comp {C T : X ⟶ X} (hC : C ≤ 𝟙 X) (hT : 𝟙 X ≤ T) : C ≤ 𝟙 X ⊓ (C ≫ T ≫ C) :=
  calc C ≤ 𝟙 X ⊓ (C ≫ C) := le_inf hC (corefl_le_comp_self hC)
    _ = 𝟙 X ⊓ (C ≫ 𝟙 X ≫ C) := by rel_step [] rfl
    _ ≤ 𝟙 X ⊓ (C ≫ T ≫ C) := inf_le_inf_left _ (comp_mono le_rfl (comp_mono hT le_rfl))

/-- A coreflexive guarding an `R` above `𝟙` on both sides keeps only itself below `𝟙`: `C ≤ 𝟙`, `𝟙 ≤ T ⟹
    𝟙 ⊓ C T C = C`; `≤` is the modular law, `≥` is `C = C 𝟙 C` (`ran(⊤ C) = C` at `T = ⊤°⊤`). -/
theorem id_inf_corefl_comp {C T : X ⟶ X} (hC : C ≤ 𝟙 X) (hT : 𝟙 X ≤ T) : 𝟙 X ⊓ (C ≫ T ≫ C) = C :=
  calc 𝟙 X ⊓ (C ≫ T ≫ C) = (𝟙 X ⊓ (C ≫ T ≫ C)) ⊓ C := by rel_step [] (inf_of_le_left (id_inf_corefl_comp_le hC T))
    _ = C := inf_of_le_right (le_id_inf_corefl_comp hC hT)

/-- `(f, g)` tabulates `R` (Freyd §2.14): `f`, `g` are maps (entire, simple), jointly monic, and `f° g = R`. A product
    of `X`, `Y` is a tabulation of `⊤ : X ⟶ Y` (B&dM 5.1, Freyd §2.15); `Tabular` asks one for every `R`. -/
structure Tabulates {T : C} (f : T ⟶ X) (g : T ⟶ Y) (R : X ⟶ Y) : Prop where
  f_entire : 𝟙 T ≤ f ≫ f°
  f_simple : f° ≫ f ≤ 𝟙 X
  g_entire : 𝟙 T ≤ g ≫ g°
  g_simple : g° ≫ g ≤ 𝟙 Y
  eq : f° ≫ g = R
  joint : f ≫ f° ⊓ g ≫ g° ≤ 𝟙 T

/-- The `eq` field of the swapped tabulation: `g° f = (f° g)° = R° = S`. -/
theorem Tabulates.swap_eq {T : C} {f : T ⟶ X} {g : T ⟶ Y} {R : X ⟶ Y} {S : Y ⟶ X} (h : Tabulates f g R) (hR : R° = S) :
    g° ≫ f = S :=
  calc g° ≫ f = (f° ≫ g)° := by rel_step [] (recip_comp f° g)
    _ = R° := by rel_step [] h.eq
    _ = S := by rel_step [] hR

/-- The `joint` field of the swapped tabulation: `g g° ⊓ f f° = f f° ⊓ g g° ≤ 𝟙`. -/
theorem Tabulates.swap_joint {T : C} {f : T ⟶ X} {g : T ⟶ Y} {R : X ⟶ Y} (h : Tabulates f g R) :
    g ≫ g° ⊓ f ≫ f° ≤ 𝟙 T :=
  calc g ≫ g° ⊓ f ≫ f° = f ≫ f° ⊓ g ≫ g° := by rel_step [] (inf_comm (g ≫ g°) (f ≫ f°))
    _ ≤ 𝟙 T := h.joint

/-- `(g, f)` tabulates `S = R°` when `(f, g)` tabulates `R`; `S` given, so a `⊤` tabulation swaps by `recip_top`. -/
theorem Tabulates.swap {T : C} {f : T ⟶ X} {g : T ⟶ Y} {R : X ⟶ Y} {S : Y ⟶ X} (h : Tabulates f g R) (hR : R° = S) :
    Tabulates g f S :=
  ⟨h.g_entire, h.g_simple, h.f_entire, h.f_simple, Tabulates.swap_eq h hR, Tabulates.swap_joint h⟩

/-- Below the projections' simplicity, `⟨𝟙, R⟩ p ≤ R R°` (B&dM 4.2): `⟨𝟙, R⟩ p ≤ 𝟙` by `p° p ≤ 𝟙`, then the modular
    law gives `⟨𝟙, R⟩ ⟨𝟙, R⟩° ≤ R q° q R° ≤ R R°`. -/
theorem meet_recip_comp_le {W : C} {p : W ⟶ X} {q : W ⟶ Y} (hp : p° ≫ p ≤ 𝟙 X) (hq : q° ≫ q ≤ 𝟙 Y) (R : X ⟶ Y) :
    (p° ⊓ R ≫ q°) ≫ p ≤ R ≫ R° :=
  calc (p° ⊓ R ≫ q°) ≫ p ≤ ((p° ⊓ R ≫ q°) ≫ p) ⊓ 𝟙 X := le_inf le_rfl (le_trans (comp_mono inf_le_left le_rfl) hp)
    _ ≤ (p° ⊓ R ≫ q°) ≫ (p ⊓ (p° ⊓ R ≫ q°)° ≫ 𝟙 X) := modular' _ _ _
    _ = (p° ⊓ R ≫ q°) ≫ (p ⊓ (p° ⊓ R ≫ q°)°) := by rel_step [] rfl
    _ ≤ (R ≫ q°) ≫ (R ≫ q°)° := comp_mono inf_le_right (le_trans inf_le_right (recip_mono inf_le_right))
    _ ≤ R ≫ R° := by rel_step [] hq

/-- `dom R ≤ ⟨𝟙, R⟩ p` for `R ≤ p° q`: `R ≤ ⟨𝟙, R⟩ q` (modular law), so `dom R ≤ dom ⟨𝟙, R⟩ ≤ ⟨𝟙, R⟩ ⟨𝟙, R⟩° ≤ ⟨𝟙, R⟩ p`. -/
theorem dom_le_meet_recip_comp {W : C} {p : W ⟶ X} {q : W ⟶ Y} {R : X ⟶ Y} (hR : R ≤ p° ≫ q) :
    dom R ≤ (p° ⊓ R ≫ q°) ≫ p :=
  calc dom R ≤ 𝟙 X ⊓ ((p° ⊓ R ≫ q°) ≫ q) ≫ ((p° ⊓ R ≫ q°) ≫ q)° :=
        inf_le_inf_left _ (comp_mono (le_trans (ge_of_eq (inf_of_le_right hR)) (modular _ _ _))
          (recip_mono (le_trans (ge_of_eq (inf_of_le_right hR)) (modular _ _ _))))
    _ ≤ dom (p° ⊓ R ≫ q°) := dom_comp_le _ _
    _ ≤ (p° ⊓ R ≫ q°) ≫ (p° ⊓ R ≫ q°)° := inf_le_right
    _ ≤ (p° ⊓ R ≫ q°) ≫ p := by rel_step [] (recip_mono (inf_le_left (a := p°) (b := R ≫ q°)))

/-- The pair `⟨𝟙, R⟩ = p° ⊓ R q°` through the first projection is `dom R` (B&dM 4.2): `p`, `q` simple and `R ≤ p° q`
    (the projections of a product); `≤` is `p° p ≤ 𝟙` and `meet_recip_comp_le`, `≥` is `dom_le_meet_recip_comp`. -/
theorem meet_recip_comp_eq_dom {W : C} {p : W ⟶ X} {q : W ⟶ Y} (hp : p° ≫ p ≤ 𝟙 X) (hq : q° ≫ q ≤ 𝟙 Y)
    {R : X ⟶ Y} (hR : R ≤ p° ≫ q) : (p° ⊓ R ≫ q°) ≫ p = dom R :=
  calc (p° ⊓ R ≫ q°) ≫ p = ((p° ⊓ R ≫ q°) ≫ p) ⊓ dom R := by rel_step [dom] (inf_of_le_left (le_inf
        (le_trans (comp_mono (inf_le_left (a := p°) (b := R ≫ q°)) (le_refl p)) hp) (meet_recip_comp_le hp hq R)))
    _ = dom R := inf_of_le_right (dom_le_meet_recip_comp hR)

end Allegory

namespace DistributiveAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, DistribLattice (X ⟶ Y)] [∀ X Y : C, OrderBot (X ⟶ Y)]
  [DistributiveAllegory C] {S S' X Y X' Y' Z W : C}
open Allegory

/-- `(R ⊔ S)° = R° ⊔ S°`, the dual of `recip_inf`: `≤` is `R ⊔ S ≤ (R° ⊔ S°)°` under `°`, `≥` is `°` monotone. -/
theorem recip_sup (R S : X ⟶ Y) : (R ⊔ S)° = R° ⊔ S° :=
  calc (R ⊔ S)° = (R ⊔ S)° ⊓ (R° ⊔ S°) := by
        rel_step [] (inf_of_le_left (recip_mono (sup_le (recip_mono (le_sup_left (a := R°) (b := S°)))
          (recip_mono (le_sup_right (a := R°) (b := S°))))))
    _ = R° ⊔ S° := by
        rel_step [] (inf_of_le_right (sup_le (recip_mono (le_sup_left (a := R) (b := S)))
          (recip_mono (le_sup_right (a := R) (b := S)))))

/-- `⊥° = ⊥`: `⊥ ≤ ⊥°` under `°` gives `⊥° ≤ ⊥`. -/
theorem recip_bot : (⊥ : X ⟶ Y)° = ⊥ :=
  calc (⊥ : X ⟶ Y)° = (⊥ : X ⟶ Y)° ⊓ ⊥ := by rel_step [] (inf_of_le_left (recip_mono (bot_le (α := X ⟶ Y) (a := ⊥°))))
    _ = ⊥ := by rel_step [] (inf_of_le_right (bot_le (α := Y ⟶ X) (a := ⊥°)))

/-- `i`, `j` inject `X`, `Y` into their coproduct `S` (B&dM 5.9, Freyd §2.215): each is undone by its converse,
    the two are disjoint, and together they cover `S`. -/
structure IsCoproduct (i : X ⟶ S) (j : Y ⟶ S) : Prop where
  inl_recip : i ≫ i° = 𝟙 X
  inr_recip : j ≫ j° = 𝟙 Y
  inl_inr : i ≫ j° = ⊥
  cover : i° ≫ i ⊔ j° ≫ j = 𝟙 S

/-- `j i° = ⊥`: the converse of `inl_inr`. -/
theorem IsCoproduct.inr_inl {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) : j ≫ i° = ⊥ :=
  calc j ≫ i° = (i ≫ j°)° := by rel_step [] (recip_comp i j°)
    _ = (⊥ : X ⟶ Y)° := by rel_step [] (IsCoproduct.inl_inr h)
    _ = ⊥ := by rel_step [] (recip_bot (X := X) (Y := Y))

/-- The `cover` field of the swapped coproduct: `j° j ⊔ i° i = i° i ⊔ j° j = 𝟙`. -/
theorem IsCoproduct.swap_cover {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) : j° ≫ j ⊔ i° ≫ i = 𝟙 S :=
  calc j° ≫ j ⊔ i° ≫ i = i° ≫ i ⊔ j° ≫ j := by rel_step [] (sup_comm (j° ≫ j) (i° ≫ i))
    _ = 𝟙 S := by rel_step [] h.cover

/-- `(j, i)` is a coproduct when `(i, j)` is: the axioms are symmetric, `cover` up to `sup_comm`. -/
theorem IsCoproduct.swap {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) : IsCoproduct j i :=
  ⟨h.inr_recip, h.inl_recip, h.inr_inl, h.swap_cover⟩

/-- `i° i ≤ 𝟙`: a coproduct injection is simple, one arm of `cover`. -/
theorem IsCoproduct.inl_simple {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) : i° ≫ i ≤ 𝟙 S :=
  calc i° ≫ i ≤ i° ≫ i ⊔ j° ≫ j := by rel_step [] (le_sup_left (a := i° ≫ i) (b := j° ≫ j))
    _ = 𝟙 S := by rel_step [] (IsCoproduct.cover h)

/-- On the range of `R`, disjoint from that of `S` (`S R° = ⊥`), the `S` arm of `R° f ⊔ S° g` is empty:
    `dom R° (R° f ⊔ S° g) = dom R° R° f ⊔ dom R° S° g ≤ dom R° R° f ⊔ R° (S R°)° g = dom R° R° f`. -/
theorem dom_recip_comp_sup_le {V Z : C} {R : X ⟶ V} {S : Y ⟶ V} {f : X ⟶ Z} {g : Y ⟶ Z} (hd : S ≫ R° = ⊥) :
    dom R° ≫ (R° ≫ f ⊔ S° ≫ g) ≤ dom R° ≫ R° ≫ f :=
  calc dom R° ≫ (R° ≫ f ⊔ S° ≫ g) = dom R° ≫ R° ≫ f ⊔ dom R° ≫ S° ≫ g := by
        rel_step [] (comp_sup (dom R°) (R° ≫ f) (S° ≫ g))
    _ ≤ dom R° ≫ R° ≫ f ⊔ (R° ≫ R) ≫ S° ≫ g := by rel_step [dom] (inf_le_right (a := 𝟙 V) (b := R° ≫ R°°))
    _ = dom R° ≫ R° ≫ f ⊔ R° ≫ (S ≫ R°)° ≫ g := by rel_step [] rfl
    _ = dom R° ≫ R° ≫ f ⊔ R° ≫ (⊥ : Y ⟶ X)° ≫ g := by rel_step [] hd
    _ = dom R° ≫ R° ≫ f ⊔ R° ≫ ⊥ ≫ g := by rel_step [] (recip_bot (X := Y) (Y := X))
    _ = dom R° ≫ R° ≫ f ⊔ R° ≫ ⊥ := by rel_step [] (bot_comp (X := X) g)
    _ = dom R° ≫ R° ≫ f ⊔ ⊥ := by rel_step [] (comp_bot (Z := Z) R°)
    _ = dom R° ≫ R° ≫ f := by rel_step [] (sup_bot_eq (dom R° ≫ R° ≫ f))

/-- `dom (A ⊔ B) ≤ dom A ⊔ dom B` (Freyd §2.2): `𝟙 ⊓ ·` distributes over `A (A ⊔ B)° ⊔ B (A ⊔ B)°`, each meet
    bounded by `id_inf_comp_le_dom`. -/
theorem dom_sup_le (A B : X ⟶ Y) : dom (A ⊔ B) ≤ dom A ⊔ dom B :=
  calc dom (A ⊔ B) = 𝟙 X ⊓ (A ≫ (A ⊔ B)° ⊔ B ≫ (A ⊔ B)°) := by rel_step [dom] (sup_comp A B (A ⊔ B)°)
    _ = 𝟙 X ⊓ (A ≫ (A ⊔ B)°) ⊔ 𝟙 X ⊓ (B ≫ (A ⊔ B)°) := by rel_step [] (inf_sup_left (𝟙 X) (A ≫ (A ⊔ B)°) (B ≫ (A ⊔ B)°))
    _ ≤ dom A ⊔ dom B := sup_le_sup (id_inf_comp_le_dom A (A ⊔ B)°) (id_inf_comp_le_dom B (A ⊔ B)°)

/-- `dom (A ⊔ B) = dom A ⊔ dom B` (Freyd §2.2): `≤` is `dom_sup_le`; `≥` is `dom` monotone. -/
theorem dom_sup (A B : X ⟶ Y) : dom (A ⊔ B) = dom A ⊔ dom B :=
  calc dom (A ⊔ B) = dom (A ⊔ B) ⊓ (dom A ⊔ dom B) := by rel_step [] (inf_of_le_left (dom_sup_le A B))
    _ = dom A ⊔ dom B := by
        rel_step [] (inf_of_le_right (sup_le (dom_mono (le_sup_left (a := A) (b := B))) (dom_mono (le_sup_right (a := A) (b := B)))))

/-- `V ≤ dom A V ⊔ dom B V` for `V ≤ (A ⊔ B) K`: `V = dom V V` with `dom V ≤ dom (A ⊔ B)` and `dom_sup`. -/
theorem le_dom_comp_sup {A B : X ⟶ Y} {K : Y ⟶ Z} {V : X ⟶ Z} (h : V ≤ (A ⊔ B) ≫ K) :
    V ≤ dom A ≫ V ⊔ dom B ≫ V :=
  calc V = dom V ≫ V := by rel_step [] (dom_comp_self V)
    _ ≤ dom ((A ⊔ B) ≫ K) ≫ V := by rel_step [] (dom_mono h)
    _ ≤ dom (A ⊔ B) ≫ V := by rel_step [] (dom_comp_le (A ⊔ B) K)
    _ = (dom A ⊔ dom B) ≫ V := by rel_step [] (dom_sup A B)
    _ = dom A ≫ V ⊔ dom B ≫ V := by rel_step [] (sup_comp (dom A) (dom B) V)

/-- A relation below `(A ⊔ B) K` splits by the domains of `A` and `B`: `V = dom A V ⊔ dom B V`; `≤` is
    `le_dom_comp_sup`, `≥` holds as a domain is below `𝟙`. -/
theorem eq_dom_comp_sup_of_le {A B : X ⟶ Y} {K : Y ⟶ Z} {V : X ⟶ Z} (h : V ≤ (A ⊔ B) ≫ K) :
    V = dom A ≫ V ⊔ dom B ≫ V :=
  calc V = V ⊓ (dom A ≫ V ⊔ dom B ≫ V) := by rel_step [] (inf_of_le_left (le_dom_comp_sup h))
    _ = dom A ≫ V ⊔ dom B ≫ V := by
        rel_step [dom] (inf_of_le_right (sup_le (comp_mono (inf_le_left (a := 𝟙 X) (b := A ≫ A°)) (le_refl V))
          (comp_mono (inf_le_left (a := 𝟙 X) (b := B ≫ B°)) (le_refl V))))

/-- **pres-union** (B&dM §8.3, p.203, proof of Theorem 8.2; freyd `pres_union`): `R` preserved by `U₁` and `U₂` is
    preserved by `U₁ ⊔ U₂`, `R (U₁ ⊔ U₂) ≤ (U₁ ⊔ U₂) Q`: composition distributes over `⊔` on both sides. -/
theorem pres_sup {R : X ⟶ X} {U₁ U₂ : X ⟶ Y} {Q : Y ⟶ Y} (h₁ : R ≫ U₁ ≤ U₁ ≫ Q) (h₂ : R ≫ U₂ ≤ U₂ ≫ Q) :
    R ≫ (U₁ ⊔ U₂) ≤ (U₁ ⊔ U₂) ≫ Q :=
  calc R ≫ (U₁ ⊔ U₂) = R ≫ U₁ ⊔ R ≫ U₂ := by rel_step [] (comp_sup R U₁ U₂)
    _ ≤ U₁ ≫ Q ⊔ U₂ ≫ Q := by rel_step [] (sup_le_sup h₁ h₂)
    _ = (U₁ ⊔ U₂) ≫ Q := by rel_step [] (sup_comp U₁ U₂ Q)

/-- `[R, T] = i° R ⊔ j° T` (B&dM 5.9), over the injections `i`, `j`. -/
def junc (i : X ⟶ S) (j : Y ⟶ S) (R : X ⟶ Z) (T : Y ⟶ Z) : S ⟶ Z := i° ≫ R ⊔ j° ≫ T

variable {i : X ⟶ S} {j : Y ⟶ S}

/-- `[R, T] U = [R U, T U]`. -/
theorem junc_comp (R : X ⟶ Z) (T : Y ⟶ Z) (U : Z ⟶ W) : junc i j R T ≫ U = junc i j (R ≫ U) (T ≫ U) :=
  calc junc i j R T ≫ U = junc i j (R ≫ U) (T ≫ U) := by rel_step [junc] (sup_comp (i° ≫ R) (j° ≫ T) U)

/-- `S S ≤ S ⟹ (S ⊔ 𝟙)(S ⊔ 𝟙) ≤ S ⊔ 𝟙` (B&dM (7.13)): the reflexive closure of a transitive `S` is transitive,
    distributing the composition over both joins. -/
theorem sup_id_comp_sup_id_le {S : X ⟶ X} (h : S ≫ S ≤ S) : (S ⊔ 𝟙 X) ≫ (S ⊔ 𝟙 X) ≤ S ⊔ 𝟙 X :=
  calc (S ⊔ 𝟙 X) ≫ (S ⊔ 𝟙 X) = S ≫ (S ⊔ 𝟙 X) ⊔ (S ⊔ 𝟙 X) := by rel_step [] (sup_comp S (𝟙 X) (S ⊔ 𝟙 X))
    _ = (S ≫ S ⊔ S) ⊔ (S ⊔ 𝟙 X) := by rel_step [] (comp_sup S S (𝟙 X))
    _ ≤ (S ⊔ S) ⊔ (S ⊔ 𝟙 X) := by rel_step [] h
    _ = S ⊔ (S ⊔ 𝟙 X) := by rel_step [] (sup_idem S)
    _ = (S ⊔ S) ⊔ 𝟙 X := by rel_step [] (sup_assoc S S (𝟙 X))
    _ = S ⊔ 𝟙 X := by rel_step [] (sup_idem S)

/-- `𝟙 = 𝟙° ≤ (Q ⊔ 𝟙)°` (B&dM Ex 7.41, the `𝟙` of `est(Q)`'s `Q ⊔ 𝟙`): the reflexive closure's converse is
    reflexive. -/
theorem id_le_recip_sup_id (Q : X ⟶ X) : 𝟙 X ≤ (Q ⊔ 𝟙 X)° :=
  calc 𝟙 X = (𝟙 X)° := by rel_step [] rfl
    _ ≤ (Q ⊔ 𝟙 X)° := by rel_step [] (recip_mono (le_sup_right (a := Q) (b := 𝟙 X)))

/-- `i [R, T] = R`. -/
theorem inl_junc (h : IsCoproduct i j) (R : X ⟶ Z) (T : Y ⟶ Z) : i ≫ junc i j R T = R :=
  calc i ≫ junc i j R T = (i ≫ i°) ≫ R ⊔ (i ≫ j°) ≫ T := by rel_step [junc] (comp_sup i (i° ≫ R) (j° ≫ T))
    _ = R ⊔ (i ≫ j°) ≫ T := by rel_step [] (IsCoproduct.inl_recip h)
    _ = R ⊔ ⊥ ≫ T := by rel_step [] (IsCoproduct.inl_inr h)
    _ = R ⊔ ⊥ := by rel_step [] (bot_comp (X := X) T)
    _ = R := by rel_step [] (sup_bot_eq R)

/-- `[Q₁ i, Q₂ j] i° = i° Q₁` (freyd `powerRel_inl_est`, B&dM Prop 10.1): the left arm meets `i°` in `i i° = 𝟙`, the right one in `j i° = ⊥`. -/
theorem IsCoproduct.junc_comp_inl_recip {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    junc i j (Q₁ ≫ i) (Q₂ ≫ j) ≫ i° = i° ≫ Q₁ :=
  calc junc i j (Q₁ ≫ i) (Q₂ ≫ j) ≫ i° = junc i j (Q₁ ≫ i ≫ i°) (Q₂ ≫ j ≫ i°) := by
        rel_step [] (junc_comp (i := i) (j := j) (Q₁ ≫ i) (Q₂ ≫ j) i°)
    _ = junc i j Q₁ (Q₂ ≫ j ≫ i°) := by rel_step [] (IsCoproduct.inl_recip h)
    _ = junc i j Q₁ (Q₂ ≫ ⊥) := by rel_step [] (IsCoproduct.inr_inl h)
    _ = junc i j Q₁ ⊥ := by rel_step [] (comp_bot (Z := X) Q₂)
    _ = i° ≫ Q₁ ⊔ j° ≫ ⊥ := by rel_step [junc] rfl
    _ = i° ≫ Q₁ ⊔ ⊥ := by rel_step [] (comp_bot (Z := X) j°)
    _ = i° ≫ Q₁ := by rel_step [] (sup_bot_eq (i° ≫ Q₁))

/-- `j [R, T] = T`. -/
theorem inr_junc (h : IsCoproduct i j) (R : X ⟶ Z) (T : Y ⟶ Z) : j ≫ junc i j R T = T :=
  calc j ≫ junc i j R T = (j ≫ i°) ≫ R ⊔ (j ≫ j°) ≫ T := by rel_step [junc] (comp_sup j (i° ≫ R) (j° ≫ T))
    _ = ⊥ ≫ R ⊔ (j ≫ j°) ≫ T := by rel_step [] (IsCoproduct.inr_inl h)
    _ = ⊥ ⊔ (j ≫ j°) ≫ T := by rel_step [] (bot_comp (X := Y) R)
    _ = ⊥ ⊔ T := by rel_step [] (IsCoproduct.inr_recip h)
    _ = T := by rel_step [] (bot_sup_eq T)

/-- `(R + T) [U, V] = [R U, T V]`, `R + T` the sum map `[R i', T j']`. -/
theorem sumMap_junc {i' : X' ⟶ S'} {j' : Y' ⟶ S'} (h : IsCoproduct i' j') (R : X ⟶ X') (T : Y ⟶ Y') (U : X' ⟶ Z)
    (V : Y' ⟶ Z) : junc i j (R ≫ i') (T ≫ j') ≫ junc i' j' U V = junc i j (R ≫ U) (T ≫ V) :=
  calc junc i j (R ≫ i') (T ≫ j') ≫ junc i' j' U V
        = junc i j (R ≫ i' ≫ junc i' j' U V) (T ≫ j' ≫ junc i' j' U V) := by
          rel_step [] (junc_comp (i := i) (j := j) (R ≫ i') (T ≫ j') (junc i' j' U V))
    _ = junc i j (R ≫ U) (T ≫ j' ≫ junc i' j' U V) := by rel_step [] (inl_junc h U V)
    _ = junc i j (R ≫ U) (T ≫ V) := by rel_step [] (inr_junc h U V)

/-- `[R, T]° = R° i ⊔ T° j`. -/
theorem junc_recip (R : X ⟶ Z) (T : Y ⟶ Z) : (junc i j R T)° = R° ≫ i ⊔ T° ≫ j :=
  calc (junc i j R T)° = R° ≫ i ⊔ T° ≫ j := by rel_step [junc] (recip_sup (i° ≫ R) (j° ≫ T))

/-- `i [Q₁ i, Q₂ j]° i° = Q₁°` (B&dM Ex 9.5, `Q₁ + Q₂` restricted to the left summand): the converse arms meet
    `i` in `i i° = 𝟙` on the left and `i j° = ⊥` on the right. -/
theorem IsCoproduct.inl_comp_junc_recip_comp_inl_recip {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X)
    (Q₂ : Y ⟶ Y) : i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ i° = Q₁° :=
  calc i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ i° = i ≫ (i° ≫ Q₁° ≫ i ⊔ j° ≫ Q₂° ≫ j) ≫ i° := by
        rel_step [] (junc_recip (i := i) (j := j) (Q₁ ≫ i) (Q₂ ≫ j))
    _ = i ≫ (i° ≫ Q₁° ≫ i ≫ i° ⊔ j° ≫ Q₂° ≫ j ≫ i°) := by
        rel_step [] (sup_comp (i° ≫ Q₁° ≫ i) (j° ≫ Q₂° ≫ j) i°)
    _ = i ≫ i° ≫ Q₁° ≫ i ≫ i° ⊔ i ≫ j° ≫ Q₂° ≫ j ≫ i° := by
        rel_step [] (comp_sup i (i° ≫ Q₁° ≫ i ≫ i°) (j° ≫ Q₂° ≫ j ≫ i°))
    _ = i ≫ i° ≫ Q₁° ⊔ i ≫ j° ≫ Q₂° ≫ j ≫ i° := by rel_step [] (IsCoproduct.inl_recip h)
    _ = Q₁° ⊔ i ≫ j° ≫ Q₂° ≫ j ≫ i° := by rel_step [] (IsCoproduct.inl_recip h)
    _ = Q₁° ⊔ ⊥ ≫ Q₂° ≫ j ≫ i° := by rel_step [] (IsCoproduct.inl_inr h)
    _ = Q₁° ⊔ ⊥ := by rel_step [] (bot_comp (X := X) (Q₂° ≫ j ≫ i°))
    _ = Q₁° := by rel_step [] (sup_bot_eq Q₁°)

/-- `(R + T)° = R° + T°`. -/
theorem junc_sumMap_recip {i' : X' ⟶ S'} {j' : Y' ⟶ S'} (R : X ⟶ X') (T : Y ⟶ Y') :
    (junc i j (R ≫ i') (T ≫ j'))° = junc i' j' (R° ≫ i) (T° ≫ j) :=
  calc (junc i j (R ≫ i') (T ≫ j'))° = (R ≫ i')° ≫ i ⊔ (T ≫ j')° ≫ j := by
        rel_step [] (junc_recip (i := i) (j := j) (R ≫ i') (T ≫ j'))
    _ = junc i' j' (R° ≫ i) (T° ≫ j) := by rel_step [junc] rfl

/-- `[T, R]` over `(j, i)` is `[R, T]` over `(i, j)`: `⊔` commutes, so naming the summands the other way round
    changes nothing (freyd `thin_est_junc_swap`). -/
theorem junc_swap (R : X ⟶ Z) (T : Y ⟶ Z) : junc j i T R = junc i j R T :=
  calc junc j i T R = junc i j R T := by rel_step [junc] (sup_comm (j° ≫ T) (i° ≫ R))

/-- A relation below `[V₁, V₂]° K` splits by the ranges of `V₁` and `V₂`: `U = dom V₁° U ⊔ dom V₂° U`
    (freyd `est_ran_split`, `thin_est_ran_split`); `[V₁, V₂]° = V₁° i ⊔ V₂° j`, and `i`, `j` are entire. -/
theorem eq_dom_comp_junc_of_le (h : IsCoproduct i j) {V₁ : X ⟶ Z} {V₂ : Y ⟶ Z} {K : S ⟶ W} {U : Z ⟶ W}
    (hU : U ≤ (junc i j V₁ V₂)° ≫ K) : U = dom V₁° ≫ U ⊔ dom V₂° ≫ U :=
  calc U = dom (V₁° ≫ i) ≫ U ⊔ dom (V₂° ≫ j) ≫ U :=
        eq_dom_comp_sup_of_le (le_trans hU (comp_mono (le_of_eq (junc_recip V₁ V₂)) (le_refl K)))
    _ = dom V₁° ≫ U ⊔ dom (V₂° ≫ j) ≫ U := by
        rel_step [] (dom_comp_entire V₁° (inf_of_le_left (ge_of_eq (IsCoproduct.inl_recip h))))
    _ = dom V₁° ≫ U ⊔ dom V₂° ≫ U := by
        rel_step [] (dom_comp_entire V₂° (inf_of_le_left (ge_of_eq (IsCoproduct.inr_recip h))))

/-- `[R, T]` is monotone in both arguments. -/
@[gcongr] theorem junc_mono {R R' : X ⟶ Z} {T T' : Y ⟶ Z} (hR : R ≤ R') (hT : T ≤ T') :
    junc i j R T ≤ junc i j R' T' :=
  calc junc i j R T ≤ junc i j R' T := by rel_step [junc] hR
    _ ≤ junc i j R' T' := by rel_step [junc] hT

/-- `[R ⊔ R', T ⊔ T'] = [R, T] ⊔ [R', T']`. -/
theorem junc_sup (R R' : X ⟶ Z) (T T' : Y ⟶ Z) : junc i j (R ⊔ R') (T ⊔ T') = junc i j R T ⊔ junc i j R' T' :=
  calc junc i j (R ⊔ R') (T ⊔ T') = (i° ≫ R ⊔ i° ≫ R') ⊔ j° ≫ (T ⊔ T') := by rel_step [junc] (comp_sup i° R R')
    _ = (i° ≫ R ⊔ i° ≫ R') ⊔ (j° ≫ T ⊔ j° ≫ T') := by rel_step [] (comp_sup j° T T')
    _ = junc i j R T ⊔ junc i j R' T' := by
        rel_step [junc] (sup_sup_sup_comm (i° ≫ R) (i° ≫ R') (j° ≫ T) (j° ≫ T'))

/-- **B&dM 5.9**, reflection fused: `[i T, j T] = T`, a relation out of `S` is the junction of its two arms. -/
theorem junc_eta (h : IsCoproduct i j) (T : S ⟶ Z) : junc i j (i ≫ T) (j ≫ T) = T :=
  calc junc i j (i ≫ T) (j ≫ T) = junc i j i j ≫ T := by rel_step [] (junc_comp (i := i) (j := j) i j T)
    _ = T := by rel_step [] (IsCoproduct.cover h)

/-- `[A, B] ⊓ [A', B'] ≤ [A ⊓ A', B ⊓ B']`: the meet read back through `junc_eta`, and `i`, `j` pick each arm of
    both junctions (`inl_junc`, `inr_junc`). -/
theorem junc_inf_le (h : IsCoproduct i j) (A A' : X ⟶ Z) (B B' : Y ⟶ Z) :
    junc i j A B ⊓ junc i j A' B' ≤ junc i j (A ⊓ A') (B ⊓ B') :=
  calc junc i j A B ⊓ junc i j A' B'
        = junc i j (i ≫ (junc i j A B ⊓ junc i j A' B')) (j ≫ (junc i j A B ⊓ junc i j A' B')) := by
          rel_step [] (junc_eta h (junc i j A B ⊓ junc i j A' B'))
    _ ≤ junc i j (i ≫ junc i j A B ⊓ i ≫ junc i j A' B') (j ≫ (junc i j A B ⊓ junc i j A' B')) := by
          rel_step [] (comp_inf_le i (junc i j A B) (junc i j A' B'))
    _ ≤ junc i j (i ≫ junc i j A B ⊓ i ≫ junc i j A' B') (j ≫ junc i j A B ⊓ j ≫ junc i j A' B') := by
          rel_step [] (comp_inf_le j (junc i j A B) (junc i j A' B'))
    _ = junc i j (A ⊓ i ≫ junc i j A' B') (j ≫ junc i j A B ⊓ j ≫ junc i j A' B') := by rel_step [] (inl_junc h A B)
    _ = junc i j (A ⊓ A') (j ≫ junc i j A B ⊓ j ≫ junc i j A' B') := by rel_step [] (inl_junc h A' B')
    _ = junc i j (A ⊓ A') (B ⊓ j ≫ junc i j A' B') := by rel_step [] (inr_junc h A B)
    _ = junc i j (A ⊓ A') (B ⊓ B') := by rel_step [] (inr_junc h A' B')

/-- `[A, B] ⊓ [A', B'] = [A ⊓ A', B ⊓ B']`: `≤` is `junc_inf_le`, `≥` is `junc_mono`. -/
theorem junc_inf (h : IsCoproduct i j) (A A' : X ⟶ Z) (B B' : Y ⟶ Z) :
    junc i j A B ⊓ junc i j A' B' = junc i j (A ⊓ A') (B ⊓ B') :=
  calc junc i j A B ⊓ junc i j A' B' = junc i j A B ⊓ junc i j A' B' ⊓ junc i j (A ⊓ A') (B ⊓ B') := by
        rel_step [] (inf_of_le_left (junc_inf_le h A A' B B'))
    _ = junc i j (A ⊓ A') (B ⊓ B') := by
        rel_step [] (inf_of_le_right (le_inf
          (junc_mono (i := i) (j := j) (inf_le_left (a := A) (b := A')) (inf_le_left (a := B) (b := B')))
          (junc_mono (i := i) (j := j) (inf_le_right (a := A) (b := A')) (inf_le_right (a := B) (b := B')))))

/-- `R i ⊓ P i ≤ (R ⊓ P) i`: the modular law, `R i ⊓ P i ≤ (R ⊓ P i i°) i`, and `i i° = 𝟙`. -/
theorem inf_comp_inl_le (h : IsCoproduct i j) (R P : W ⟶ X) : R ≫ i ⊓ P ≫ i ≤ (R ⊓ P) ≫ i :=
  calc R ≫ i ⊓ P ≫ i ≤ (R ⊓ P ≫ i ≫ i°) ≫ i := by rel_step [] (modular R i (P ≫ i))
    _ = (R ⊓ P) ≫ i := by rel_step [] (IsCoproduct.inl_recip h)

/-- `R i ⊓ Q j ≤ ⊥`: the modular law, `R i ⊓ Q j ≤ (R ⊓ Q j i°) i`, and `j i° = ⊥`. -/
theorem inf_comp_inl_inr_le (h : IsCoproduct i j) (R : W ⟶ X) (Q : W ⟶ Y) : R ≫ i ⊓ Q ≫ j ≤ ⊥ :=
  calc R ≫ i ⊓ Q ≫ j ≤ (R ⊓ Q ≫ j ≫ i°) ≫ i := by rel_step [] (modular R i (Q ≫ j))
    _ = (R ⊓ Q ≫ ⊥) ≫ i := by rel_step [] (IsCoproduct.inr_inl h)
    _ = (R ⊓ ⊥) ≫ i := by rel_step [] (comp_bot (Z := X) Q)
    _ = ⊥ ≫ i := by rel_step [] (inf_bot_eq R)
    _ = ⊥ := by rel_step [] (bot_comp (X := W) i)

/-- `R i ⊓ (P i ⊔ Q j) = (R ⊓ P) i`: distribute; `R i ⊓ P i = (R ⊓ P) i` by `inf_comp_inl_le` and composition
    monotone, `R i ⊓ Q j = ⊥` by `inf_comp_inl_inr_le`. -/
theorem comp_inl_inf (h : IsCoproduct i j) (R P : W ⟶ X) (Q : W ⟶ Y) : R ≫ i ⊓ (P ≫ i ⊔ Q ≫ j) = (R ⊓ P) ≫ i :=
  calc R ≫ i ⊓ (P ≫ i ⊔ Q ≫ j) = R ≫ i ⊓ P ≫ i ⊔ R ≫ i ⊓ Q ≫ j := by
        rel_step [] (inf_sup_left (R ≫ i) (P ≫ i) (Q ≫ j))
    _ = R ≫ i ⊓ P ≫ i ⊓ (R ⊓ P) ≫ i ⊔ R ≫ i ⊓ Q ≫ j := by rel_step [] (inf_of_le_left (inf_comp_inl_le h R P))
    _ = (R ⊓ P) ≫ i ⊔ R ≫ i ⊓ Q ≫ j := by
        rel_step [] (inf_of_le_right (le_inf (comp_mono (inf_le_left (a := R) (b := P)) (le_refl i))
          (comp_mono (inf_le_right (a := R) (b := P)) (le_refl i))))
    _ = (R ⊓ P) ≫ i ⊔ ⊥ := by rel_step [] (bot_unique (inf_comp_inl_inr_le h R Q))
    _ = (R ⊓ P) ≫ i := by rel_step [] (sup_bot_eq ((R ⊓ P) ≫ i))

/-- `(R + T) ⊓ [P, Q] [U, V]° = (R ⊓ P U°) + (T ⊓ Q V°)`, `+` the sum map `[R i', T j']`: `junc_comp`,
    `junc_inf`, then each arm by `comp_inl_inf` (at `(j', i')` for the right arm). -/
theorem sumMap_inf_junc_recip {i' : X' ⟶ S'} {j' : Y' ⟶ S'} (h : IsCoproduct i j) (h' : IsCoproduct i' j')
    (R : X ⟶ X') (T : Y ⟶ Y') (P : X ⟶ Z) (Q : Y ⟶ Z) (U : X' ⟶ Z) (V : Y' ⟶ Z) :
    junc i j (R ≫ i') (T ≫ j') ⊓ (junc i j P Q ≫ (junc i' j' U V)°) =
      junc i j ((R ⊓ P ≫ U°) ≫ i') ((T ⊓ Q ≫ V°) ≫ j') :=
  calc junc i j (R ≫ i') (T ≫ j') ⊓ (junc i j P Q ≫ (junc i' j' U V)°)
        = junc i j (R ≫ i') (T ≫ j') ⊓ junc i j (P ≫ (junc i' j' U V)°) (Q ≫ (junc i' j' U V)°) := by
          rel_step [] (junc_comp (i := i) (j := j) P Q (junc i' j' U V)°)
    _ = junc i j (R ≫ i' ⊓ P ≫ (junc i' j' U V)°) (T ≫ j' ⊓ Q ≫ (junc i' j' U V)°) := by
          rel_step [] (junc_inf h (R ≫ i') (P ≫ (junc i' j' U V)°) (T ≫ j') (Q ≫ (junc i' j' U V)°))
    _ = junc i j (R ≫ i' ⊓ P ≫ (U° ≫ i' ⊔ V° ≫ j')) (T ≫ j' ⊓ Q ≫ (U° ≫ i' ⊔ V° ≫ j')) := by
          rel_step [] (junc_recip (i := i') (j := j') U V)
    _ = junc i j (R ≫ i' ⊓ (P ≫ U° ≫ i' ⊔ P ≫ V° ≫ j')) (T ≫ j' ⊓ Q ≫ (U° ≫ i' ⊔ V° ≫ j')) := by
          rel_step [] (comp_sup P (U° ≫ i') (V° ≫ j'))
    _ = junc i j (R ≫ i' ⊓ (P ≫ U° ≫ i' ⊔ P ≫ V° ≫ j')) (T ≫ j' ⊓ (Q ≫ U° ≫ i' ⊔ Q ≫ V° ≫ j')) := by
          rel_step [] (comp_sup Q (U° ≫ i') (V° ≫ j'))
    _ = junc i j ((R ⊓ P ≫ U°) ≫ i') (T ≫ j' ⊓ (Q ≫ U° ≫ i' ⊔ Q ≫ V° ≫ j')) := by
          rel_step [] (comp_inl_inf h' R (P ≫ U°) (P ≫ V°))
    _ = junc i j ((R ⊓ P ≫ U°) ≫ i') (T ≫ j' ⊓ (Q ≫ V° ≫ j' ⊔ Q ≫ U° ≫ i')) := by
          rel_step [] (sup_comm (Q ≫ U° ≫ i') (Q ≫ V° ≫ j'))
    _ = junc i j ((R ⊓ P ≫ U°) ≫ i') ((T ⊓ Q ≫ V°) ≫ j') := by
          rel_step [] (comp_inl_inf (IsCoproduct.swap h') T (Q ≫ V°) (Q ≫ U°))

/-- **B&dM 5.9**, the universal property read back by `i`: `[R, T] = [R', T'] ⟹ R = R'`, `inl_junc` on both sides. -/
theorem junc_inj_left (h : IsCoproduct i j) {R R' : X ⟶ Z} {T T' : Y ⟶ Z} (e : junc i j R T = junc i j R' T') :
    R = R' :=
  calc R = i ≫ junc i j R T := by rel_step [] (inl_junc h R T)
    _ = i ≫ junc i j R' T' := by rel_step [] e
    _ = R' := by rel_step [] (inl_junc h R' T')

/-- **B&dM 5.9** read back by `j`: `[R, T] = [R', T'] ⟹ T = T'`, `inr_junc` on both sides. -/
theorem junc_inj_right (h : IsCoproduct i j) {R R' : X ⟶ Z} {T T' : Y ⟶ Z} (e : junc i j R T = junc i j R' T') :
    T = T' :=
  calc T = j ≫ junc i j R T := by rel_step [] (inr_junc h R T)
    _ = j ≫ junc i j R' T' := by rel_step [] e
    _ = T' := by rel_step [] (inr_junc h R' T')

end DistributiveAllegory

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [DivisionAllegory C] {V X Y Z : C}

-- the divisions' one spelling, as on `Core.Rel` (`Rel/Core/Div.lean`); in scope beside `Allegory`'s `°`
scoped infixl:70 " / " => DivisionAllegory.rdiv
@[inherit_doc DivisionAllegory.ldiv] scoped infix:70 (priority := high) " \\ " => DivisionAllegory.ldiv

/-- `R ≤ R' ⟹ R / S ≤ R' / S`: `· / S` is a right adjoint, so monotone; `R = R ⊓ R'` reads the premise. -/
@[gcongr] theorem rdiv_mono {R R' : X ⟶ Z} (S : Y ⟶ Z) (h : R ≤ R') : R / S ≤ R' / S :=
  calc R / S = (R ⊓ R') / S := by rel_step [] (inf_of_le_left h)
    _ ≤ R' / S := GaloisConnection.monotone_u (galois_rdiv S) (inf_le_right (a := R) (b := R'))

/-- `R ≤ R' ⟹ S \ R ≤ S \ R'`: `S \ ·` is a right adjoint, so monotone. -/
@[gcongr] theorem ldiv_mono {R R' : X ⟶ Z} (S : X ⟶ Y) (h : R ≤ R') : S \ R ≤ S \ R' :=
  calc S \ R = S \ (R ⊓ R') := by rel_step [] (inf_of_le_left h)
    _ ≤ S \ R' := GaloisConnection.monotone_u (galois_ldiv S) (inf_le_right (a := R) (b := R'))

/-- `R / (S₁ S₂) ≤ (R / S₂) / S₁`: the units of `· S₁` and `· S₂`, then the counit of `· S₁ S₂`. -/
theorem rdiv_comp_le_rdiv (R : V ⟶ Z) (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) : R / (S₁ ≫ S₂) ≤ R / S₂ / S₁ :=
  calc R / (S₁ ≫ S₂) ≤ ((R / (S₁ ≫ S₂)) ≫ S₁) / S₁ :=
        GaloisConnection.le_u_l (galois_rdiv S₁) (R / (S₁ ≫ S₂))
    _ ≤ ((((R / (S₁ ≫ S₂)) ≫ S₁) ≫ S₂) / S₂) / S₁ := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv S₂) ((R / (S₁ ≫ S₂)) ≫ S₁))
    _ ≤ R / S₂ / S₁ := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv (S₁ ≫ S₂)) R)

/-- `(R / S₂) / S₁ ≤ R / (S₁ S₂)`: the unit of `· S₁ S₂`, then the counits of `· S₁` and `· S₂`. -/
theorem rdiv_le_rdiv_comp (R : V ⟶ Z) (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) : R / S₂ / S₁ ≤ R / (S₁ ≫ S₂) :=
  calc R / S₂ / S₁ ≤ ((R / S₂ / S₁) ≫ S₁ ≫ S₂) / (S₁ ≫ S₂) :=
        GaloisConnection.le_u_l (galois_rdiv (S₁ ≫ S₂)) (R / S₂ / S₁)
    _ ≤ ((R / S₂) ≫ S₂) / (S₁ ≫ S₂) := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv S₁) (R / S₂))
    _ ≤ R / (S₁ ≫ S₂) := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv S₂) R)

/-- Right adjoints compose: `R / (S₁ S₂) = (R / S₂) / S₁`. -/
theorem rdiv_comp (R : V ⟶ Z) (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) : R / S₁ ≫ S₂ = R / S₂ / S₁ :=
  calc R / S₁ ≫ S₂ = R / S₁ ≫ S₂ ⊓ R / S₂ / S₁ := by rel_step [] (inf_of_le_left (rdiv_comp_le_rdiv R S₁ S₂))
    _ = R / S₂ / S₁ := by rel_step [] (inf_of_le_right (rdiv_le_rdiv_comp R S₁ S₂))

/-- `R (A / m) ≤ (R A) / m`: the unit of `(· m) ⊣ (· / m)`, then its counit `(A / m) m ≤ A` under `R`. -/
theorem comp_rdiv_le (R : V ⟶ X) (A : X ⟶ Z) (m : Y ⟶ Z) : R ≫ (A / m) ≤ R ≫ A / m :=
  calc R ≫ (A / m) ≤ (R ≫ (A / m) ≫ m) / m := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv m) (R ≫ (A / m)))
    _ ≤ R ≫ A / m := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv m) A)

/-- `T m ≤ m ⟹ (A / m) T ≤ A / m`: the unit of `(· m) ⊣ (· / m)`, `T m ≤ m`, then the counit. -/
theorem rdiv_comp_le {A : V ⟶ Z} {m : Y ⟶ Z} {T : Y ⟶ Y} (h : T ≫ m ≤ m) : (A / m) ≫ T ≤ A / m :=
  calc (A / m) ≫ T ≤ ((A / m) ≫ T ≫ m) / m := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv m) ((A / m) ≫ T))
    _ ≤ ((A / m) ≫ m) / m := by rel_step [] h
    _ ≤ A / m := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv m) A)

/-- `(S₁ S₂) \ R ≤ S₂ \ (S₁ \ R)`: the units of `S₂ ·` and `S₁ ·`, then the counit of `S₁ S₂ ·`. -/
theorem ldiv_comp_le_ldiv (S₁ : V ⟶ X) (S₂ : X ⟶ Y) (R : V ⟶ Z) : S₁ ≫ S₂ \ R ≤ (S₂) \ (S₁ \ R) :=
  calc S₁ ≫ S₂ \ R ≤ (S₂) \ (S₂ ≫ (S₁ ≫ S₂ \ R)) := GaloisConnection.le_u_l (galois_ldiv S₂) (S₁ ≫ S₂ \ R)
    _ ≤ (S₂) \ (S₁ \ (S₁ ≫ S₂ ≫ (S₁ ≫ S₂ \ R))) := by
        rel_step [] (GaloisConnection.le_u_l (galois_ldiv S₁) (S₂ ≫ (S₁ ≫ S₂ \ R)))
    _ ≤ (S₂) \ (S₁ \ R) := by rel_step [] (GaloisConnection.l_u_le (galois_ldiv (S₁ ≫ S₂)) R)

/-- `S₂ \ (S₁ \ R) ≤ (S₁ S₂) \ R`: the unit of `S₁ S₂ ·`, then the counits of `S₂ ·` and `S₁ ·`. -/
theorem ldiv_le_ldiv_comp (S₁ : V ⟶ X) (S₂ : X ⟶ Y) (R : V ⟶ Z) : (S₂) \ (S₁ \ R) ≤ S₁ ≫ S₂ \ R :=
  calc (S₂) \ (S₁ \ R) ≤ (S₁ ≫ S₂) \ (S₁ ≫ S₂ ≫ ((S₂) \ (S₁ \ R))) := by
        rel_step [] (GaloisConnection.le_u_l (galois_ldiv (S₁ ≫ S₂)) ((S₂) \ (S₁ \ R)))
    _ ≤ (S₁ ≫ S₂) \ (S₁ ≫ (S₁ \ R)) := by rel_step [] (GaloisConnection.l_u_le (galois_ldiv S₂) (S₁ \ R))
    _ ≤ (S₁ ≫ S₂) \ R := by rel_step [] (GaloisConnection.l_u_le (galois_ldiv S₁) R)

/-- `(S₁ S₂) \ R = S₂ \ (S₁ \ R)`. -/
theorem ldiv_comp (S₁ : V ⟶ X) (S₂ : X ⟶ Y) (R : V ⟶ Z) : S₁ ≫ S₂ \ R = (S₂) \ (S₁ \ R) :=
  calc S₁ ≫ S₂ \ R = S₁ ≫ S₂ \ R ⊓ (S₂) \ (S₁ \ R) := by rel_step [] (inf_of_le_left (ldiv_comp_le_ldiv S₁ S₂ R))
    _ = (S₂) \ (S₁ \ R) := by rel_step [] (inf_of_le_right (ldiv_le_ldiv_comp S₁ S₂ R))

/-- `(R ⊓ R') / S = R / S ⊓ R' / S`: `· / S` is a right adjoint, so it keeps meets. -/
theorem rdiv_inf (R R' : X ⟶ Z) (S : Y ⟶ Z) : (R ⊓ R') / S = R / S ⊓ R' / S :=
  calc (R ⊓ R') / S = R / S ⊓ R' / S := by rel_step [] (GaloisConnection.u_inf (galois_rdiv S) (b₁ := R) (b₂ := R'))

/-- `S \ (R ⊓ R') = S \ R ⊓ S \ R'`: `S \ ·` is a right adjoint, so it keeps meets. -/
theorem ldiv_inf (S : X ⟶ Y) (R R' : X ⟶ Z) : S \ (R ⊓ R') = S \ R ⊓ S \ R' :=
  calc S \ (R ⊓ R') = S \ R ⊓ S \ R' := by rel_step [] (GaloisConnection.u_inf (galois_ldiv S) (b₁ := R) (b₂ := R'))

/-- `R / (S ⊔ T) ≤ R / S ⊓ R / T`: the units of `· S` and `· T`, `S, T ≤ S ⊔ T`, the counit of `· (S ⊔ T)`. -/
theorem rdiv_sup_le {C : Type u} [Category.{v} C] [∀ X Y : C, Lattice (X ⟶ Y)] [DivisionAllegory C] {X Y Z : C}
    (R : X ⟶ Z) (S T : Y ⟶ Z) : R / (S ⊔ T) ≤ R / S ⊓ R / T :=
  calc R / (S ⊔ T) = R / (S ⊔ T) ⊓ R / (S ⊔ T) := by rel_step [] (inf_idem (R / (S ⊔ T)))
    _ ≤ ((R / (S ⊔ T)) ≫ S) / S ⊓ ((R / (S ⊔ T)) ≫ T) / T := by
        rel_step [] (inf_le_inf (GaloisConnection.le_u_l (galois_rdiv S) (R / (S ⊔ T)))
          (GaloisConnection.le_u_l (galois_rdiv T) (R / (S ⊔ T))))
    _ ≤ ((R / (S ⊔ T)) ≫ (S ⊔ T)) / S ⊓ ((R / (S ⊔ T)) ≫ T) / T := by rel_step [] (le_sup_left (a := S) (b := T))
    _ ≤ ((R / (S ⊔ T)) ≫ (S ⊔ T)) / S ⊓ ((R / (S ⊔ T)) ≫ (S ⊔ T)) / T := by
        rel_step [] (le_sup_right (a := S) (b := T))
    _ ≤ R / S ⊓ R / T := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv (S ⊔ T)) R)

/-- `R / S ⊓ R / T ≤ R / (S ⊔ T)`: the unit of `· (S ⊔ T)`, which keeps `⊔` (a left adjoint), then each counit. -/
theorem le_rdiv_sup {C : Type u} [Category.{v} C] [∀ X Y : C, Lattice (X ⟶ Y)] [DivisionAllegory C] {X Y Z : C}
    (R : X ⟶ Z) (S T : Y ⟶ Z) : R / S ⊓ R / T ≤ R / (S ⊔ T) :=
  calc R / S ⊓ R / T ≤ ((R / S ⊓ R / T) ≫ (S ⊔ T)) / (S ⊔ T) :=
        GaloisConnection.le_u_l (galois_rdiv (S ⊔ T)) (R / S ⊓ R / T)
    _ = ((R / S ⊓ R / T) ≫ S ⊔ (R / S ⊓ R / T) ≫ T) / (S ⊔ T) := by
        rel_step [] (GaloisConnection.l_sup (galois_ldiv (R / S ⊓ R / T)) (a₁ := S) (a₂ := T))
    _ ≤ ((R / S) ≫ S ⊔ (R / S ⊓ R / T) ≫ T) / (S ⊔ T) := by rel_step [] (inf_le_left (a := R / S) (b := R / T))
    _ ≤ ((R / S) ≫ S ⊔ (R / T) ≫ T) / (S ⊔ T) := by rel_step [] (inf_le_right (a := R / S) (b := R / T))
    _ ≤ (R ⊔ R) / (S ⊔ T) := by
        rel_step [] (sup_le_sup (GaloisConnection.l_u_le (galois_rdiv S) R) (GaloisConnection.l_u_le (galois_rdiv T) R))
    _ = R / (S ⊔ T) := by rel_step [] (sup_idem R)

/-- `R / (S ⊔ T) = R / S ⊓ R / T`: `R / ·` turns joins into meets. -/
theorem rdiv_sup {C : Type u} [Category.{v} C] [∀ X Y : C, Lattice (X ⟶ Y)] [DivisionAllegory C] {X Y Z : C}
    (R : X ⟶ Z) (S T : Y ⟶ Z) : R / (S ⊔ T) = R / S ⊓ R / T :=
  calc R / (S ⊔ T) = R / (S ⊔ T) ⊓ (R / S ⊓ R / T) := by rel_step [] (inf_of_le_left (rdiv_sup_le R S T))
    _ = R / S ⊓ R / T := by rel_step [] (inf_of_le_right (le_rdiv_sup R S T))

end DivisionAllegory

namespace Allegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [Allegory C] {X Y Z : C}

/-- `f R ⊓ f T ≤ f (R ⊓ T)` for a simple `f`: `modular'` at `f`, `R`, `f T`, then `f° f ≤ 𝟙`. -/
theorem simple_comp_inf_ge {f : X ⟶ Y} (hS : f° ≫ f ≤ 𝟙 Y) (R T : Y ⟶ Z) : f ≫ R ⊓ f ≫ T ≤ f ≫ (R ⊓ T) :=
  calc f ≫ R ⊓ f ≫ T ≤ f ≫ (R ⊓ (f° ≫ f ≫ T)) := modular' _ _ _
    _ ≤ f ≫ (R ⊓ T) := by rel_step [] hS

/-- A simple `f` (`f° f ≤ 𝟙`) distributes over meets on its right (Freyd §2.13): `≤` is `comp_inf_le`, `≥` is
    `simple_comp_inf_ge`. -/
theorem simple_comp_inf {f : X ⟶ Y} (hS : f° ≫ f ≤ 𝟙 Y) (R T : Y ⟶ Z) : f ≫ (R ⊓ T) = f ≫ R ⊓ f ≫ T :=
  calc f ≫ (R ⊓ T) = f ≫ (R ⊓ T) ⊓ (f ≫ R ⊓ f ≫ T) := by rel_step [] (inf_of_le_left (comp_inf_le f R T))
    _ = f ≫ R ⊓ f ≫ T := inf_of_le_right (simple_comp_inf_ge hS R T)

/-- `(R ⊓ T f°) f ≤ R f ⊓ T` for a simple `f`: each meetand through `f`, then `f° f ≤ 𝟙`. -/
theorem inf_comp_simple_le {f : Y ⟶ Z} (hS : f° ≫ f ≤ 𝟙 Z) (R : X ⟶ Y) (T : X ⟶ Z) : (R ⊓ T ≫ f°) ≫ f ≤ R ≫ f ⊓ T :=
  calc (R ⊓ T ≫ f°) ≫ f ≤ R ≫ f ⊓ (T ≫ f°) ≫ f := le_inf (comp_mono inf_le_left le_rfl) (comp_mono inf_le_right le_rfl)
    _ ≤ R ≫ f ⊓ T := by rel_step [] hS

/-- A simple `f` cancels a meet on the left: `(R ⊓ T f°) f = R f ⊓ T`; `≤` is `inf_comp_simple_le`, `≥` the modular
    law. -/
theorem inf_comp_simple {f : Y ⟶ Z} (hS : f° ≫ f ≤ 𝟙 Z) (R : X ⟶ Y) (T : X ⟶ Z) : (R ⊓ T ≫ f°) ≫ f = R ≫ f ⊓ T :=
  calc (R ⊓ T ≫ f°) ≫ f = ((R ⊓ T ≫ f°) ≫ f) ⊓ (R ≫ f ⊓ T) := by rel_step [] (inf_of_le_left (inf_comp_simple_le hS R T))
    _ = R ≫ f ⊓ T := inf_of_le_right (modular R f T)

/-- `f° (R ⊓ f T) ≤ f° R ⊓ T` for a simple `f`: each meetand through `f°`, then `f° f ≤ 𝟙`. -/
theorem recip_comp_inf_simple_le {f : X ⟶ Y} (hS : f° ≫ f ≤ 𝟙 Y) (R : X ⟶ Z) (T : Y ⟶ Z) :
    f° ≫ (R ⊓ f ≫ T) ≤ f° ≫ R ⊓ T :=
  calc f° ≫ (R ⊓ f ≫ T) ≤ f° ≫ R ⊓ f° ≫ f ≫ T := by rel_step [] (comp_inf_le f° R (f ≫ T))
    _ ≤ f° ≫ R ⊓ T := by rel_step [] hS

/-- A simple `f` cancels a meet on the right of `f°`: `f° (R ⊓ f T) = f° R ⊓ T` (the converse of `inf_comp_simple`);
    `≤` is `recip_comp_inf_simple_le`, `≥` the modular law at `f°`. -/
theorem recip_comp_inf_simple {f : X ⟶ Y} (hS : f° ≫ f ≤ 𝟙 Y) (R : X ⟶ Z) (T : Y ⟶ Z) :
    f° ≫ (R ⊓ f ≫ T) = f° ≫ R ⊓ T :=
  calc f° ≫ (R ⊓ f ≫ T) = f° ≫ (R ⊓ f ≫ T) ⊓ (f° ≫ R ⊓ T) := by
        rel_step [] (inf_of_le_left (recip_comp_inf_simple_le hS R T))
    _ = f° ≫ (R ⊓ f°° ≫ T) ⊓ (f° ≫ R ⊓ T) := by rel_step [] (recip_recip f)
    _ = f° ≫ R ⊓ T := by rel_step [] (inf_of_le_right (modular' f° R T))
/-- `(· f) ⊣ (· f°)` for a map `f` (table 0.1a row `·f ⊣ ·f°`), as Mathlib's `GaloisConnection` for `u_unique` and the
    `l_sup` `u_inf` cells: both sides monotone, the unit `T ≤ T f f°` (`f` entire) and the counit `R f° f ≤ R` (`f` simple). -/
theorem galois_comp_map {f : Y ⟶ Z} (hE : 𝟙 Y ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Z) :
    GaloisConnection (fun T : X ⟶ Y => T ≫ f) (· ≫ f°) :=
  GaloisConnection.monotone_intro (fun _ _ h => by rel_step [] h) (fun _ _ h => by rel_step [] h)
    (fun T => calc T = T ≫ 𝟙 Y := by rel_step [] rfl
      _ ≤ T ≫ f ≫ f° := by rel_step [] hE
      _ = (T ≫ f) ≫ f° := by rel_step [] rfl)
    (fun R => calc (R ≫ f°) ≫ f = R ≫ f° ≫ f := by rel_step [] rfl
      _ ≤ R ≫ 𝟙 Z := by rel_step [] hS
      _ = R := by rel_step [] rfl)

/-- `(f° ·) ⊣ (f ·)` for a map `f` (row `f° · ⊣ f ·`), as Mathlib's `GaloisConnection`: both sides monotone, the unit
    `T ≤ f f° T` (`f` entire) and the counit `f° f R ≤ R` (`f` simple). -/
theorem galois_map_comp {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Y) :
    GaloisConnection (fun T : X ⟶ Z => f° ≫ T) (f ≫ ·) :=
  GaloisConnection.monotone_intro (fun _ _ h => by rel_step [] h) (fun _ _ h => by rel_step [] h)
    (fun T => calc T = 𝟙 X ≫ T := by rel_step [] rfl
      _ ≤ (f ≫ f°) ≫ T := by rel_step [] hE
      _ = f ≫ f° ≫ T := by rel_step [] rfl)
    (fun R => calc f° ≫ f ≫ R = (f° ≫ f) ≫ R := by rel_step [] rfl
      _ ≤ 𝟙 Y ≫ R := by rel_step [] hS
      _ = R := by rel_step [] rfl)

end Allegory

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [DivisionAllegory C] {X Y Z : C}
open Allegory

/-- `R / f ≤ R f°` for an entire `f` (`𝟙 ≤ f f°`): `R / f ≤ (R / f) f f°`, then the counit `(R / f) f ≤ R`. -/
theorem rdiv_map_le {f : Y ⟶ Z} (hE : 𝟙 Y ≤ f ≫ f°) (R : X ⟶ Z) : R / f ≤ R ≫ f° :=
  calc R / f ≤ (R / f) ≫ f ≫ f° := by rel_step [] hE
    _ ≤ R ≫ f° := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv f) R)

/-- `R f° ≤ R / f` for a simple `f` (`f° f ≤ 𝟙`): the unit of `(· f) ⊣ (· / f)`, then `R f° f ≤ R`. -/
theorem le_rdiv_map {f : Y ⟶ Z} (hS : f° ≫ f ≤ 𝟙 Z) (R : X ⟶ Z) : R ≫ f° ≤ R / f :=
  calc R ≫ f° ≤ (R ≫ f° ≫ f) / f := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv f) (R ≫ f°))
    _ ≤ R / f := by rel_step [] (GaloisConnection.monotone_u (galois_rdiv f) (comp_mono (le_refl R) hS))

/-- Dividing by a map `f` (entire `𝟙 ≤ f f°`, simple `f° f ≤ 𝟙`) is composing with `f°`: `R / f = R f°`;
    `≤` is `rdiv_map_le`, `≥` is `le_rdiv_map`. -/
theorem rdiv_map {f : Y ⟶ Z} (hE : 𝟙 Y ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Z) (R : X ⟶ Z) : R / f = R ≫ f° :=
  calc R / f = R / f ⊓ R ≫ f° := by rel_step [] (inf_of_le_left (rdiv_map_le hE R))
    _ = R ≫ f° := by rel_step [] (inf_of_le_right (le_rdiv_map hS R))

/-- `A / m ≤ f (f° A / m)` for `f f° = 𝟙` (freyd `powerRel_inl_est`, B&dM Prop 10.1): `A / m = f f° (A / m)`, then `comp_rdiv_le` under `f`. -/
theorem rdiv_le_comp_rdiv {V : C} {f : V ⟶ X} (hf : f ≫ f° = 𝟙 V) (A : V ⟶ Z) (m : Y ⟶ Z) : A / m ≤ f ≫ (f° ≫ A / m) :=
  calc A / m = f ≫ f° ≫ (A / m) := by rel_step [] hf
    _ ≤ f ≫ (f° ≫ A / m) := by rel_step [] (comp_rdiv_le f° A m)

/-- `f (f° A / m) = A / m` for `f f° = 𝟙` (a coproduct injection; freyd `powerRel_inl_est`, B&dM Prop 10.1): `comp_rdiv_le` and `rdiv_le_comp_rdiv` as the two
    sides of a meet. -/
theorem comp_rdiv_eq_rdiv {V : C} {f : V ⟶ X} (hf : f ≫ f° = 𝟙 V) (A : V ⟶ Z) (m : Y ⟶ Z) : f ≫ (f° ≫ A / m) = A / m :=
  calc f ≫ (f° ≫ A / m) = f ≫ (f° ≫ A / m) ⊓ f ≫ f° ≫ A / m := by
        rel_step [] (inf_of_le_left (comp_rdiv_le f (f° ≫ A) m))
    _ = f ≫ (f° ≫ A / m) ⊓ A / m := by rel_step [] hf
    _ = A / m := by rel_step [] (inf_of_le_right (rdiv_le_comp_rdiv hf A m))

/-- `R° L ≤ S°` for any `L ≤ (S / R)°`: the converse of the counit `(S / R) R ≤ S`. The right halves of `Λ` and of
    `est` are its instances, so their laws hold for any relation below them (a partial `Λ` on arrays as well). -/
theorem recip_comp_le_recip {W : C} {R : X ⟶ Y} {S : W ⟶ Y} {L : X ⟶ W} (h : L ≤ (S / R)°) : R° ≫ L ≤ S° :=
  calc R° ≫ L ≤ R° ≫ (S / R)° := comp_mono (le_refl R°) h
    _ = ((S / R) ≫ R)° := by rel_step [] (recip_comp (S / R) R)
    _ ≤ S° := recip_mono (GaloisConnection.l_u_le (galois_rdiv R) S)

/-- **thin-defn** (companion 08-thinning, p.80): `thin(E, Q) = (E / E) ⊓ (E° \ (Q° E°))`, the `E`-subsets each of whose
    dropped members is `Q`-below a kept one. `E` is any membership relation, so the set model's `∋` and the list
    model's `∋` both instantiate it. -/
def thin (E : Y ⟶ X) (Q : X ⟶ X) : Y ⟶ Y := E / E ⊓ E° \ Q° ≫ E°

/-- **thin-laws** row 2 (p.80): `thin(Q) E ≤ E`, thinning only shrinks, by the counit of `(· E) ⊣ (· / E)`. -/
theorem thin_comp_le (E : Y ⟶ X) (Q : X ⟶ X) : thin E Q ≫ E ≤ E :=
  calc thin E Q ≫ E ≤ (E / E) ≫ E := comp_mono (inf_le_left (a := E / E) (b := E° \ Q° ≫ E°)) (le_refl E)
    _ ≤ E := GaloisConnection.l_u_le (galois_rdiv E) E

/-- **thin-laws** row 3 (p.80): `E° thin(Q) ≤ Q° E°`, by the counit of `(E° ·) ⊣ (E° \ ·)`. -/
theorem recip_comp_thin_le (E : Y ⟶ X) (Q : X ⟶ X) : E° ≫ thin E Q ≤ Q° ≫ E° :=
  calc E° ≫ thin E Q ≤ E° ≫ (E° \ Q° ≫ E°) := comp_mono (le_refl E°) (inf_le_right (a := E / E) (b := E° \ Q° ≫ E°))
    _ ≤ Q° ≫ E° := GaloisConnection.l_u_le (galois_ldiv E°) (Q° ≫ E°)

/-- **thin-laws** row 4 (p.80): `thin` is monotone in `Q`, `E° \ ·` being a right adjoint. -/
theorem thin_mono (E : Y ⟶ X) {Q R : X ⟶ X} (h : Q ≤ R) : thin E Q ≤ thin E R :=
  calc thin E Q ≤ thin E R := by rel_step [thin] h

/-- **thin-laws** row 5 (p.80): a reflexive `Q` keeps the whole subset, by the units of both adjunctions. -/
theorem id_le_thin (E : Y ⟶ X) {Q : X ⟶ X} (h : 𝟙 X ≤ Q) : 𝟙 Y ≤ thin E Q :=
  calc 𝟙 Y ≤ 𝟙 Y ≫ E / E ⊓ E° \ E° ≫ 𝟙 Y :=
        le_inf (GaloisConnection.le_u_l (galois_rdiv E) _) (GaloisConnection.le_u_l (galois_ldiv E°) _)
    _ = E / E ⊓ E° \ (𝟙 X)° ≫ E° := by rel_step [] rfl
    _ ≤ thin E Q := inf_le_inf_left _ (GaloisConnection.monotone_u (galois_ldiv E°) (comp_mono (recip_mono h) le_rfl))

end DivisionAllegory

/-! ### Inductive relations (B&dM §6.4, pp.146–147): `R` is inductive when `Z / R ≤ Z` forces `Z = ⊤` -/

namespace Allegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [∀ X Y : C, OrderTop (X ⟶ Y)] [Allegory C]
  {X Y : C}

/-- `⊤° = ⊤`: `°` is an order isomorphism. -/
theorem recip_top : (⊤ : X ⟶ Y)° = ⊤ :=
  calc (⊤ : X ⟶ Y)° = (⊤ : X ⟶ Y)° ⊓ ⊤ := by rel_step [] (inf_of_le_left (le_top (α := Y ⟶ X) (a := ⊤°)))
    _ = (⊤ : X ⟶ Y)° ⊓ (⊤ : Y ⟶ X)°° := by rel_step [] rfl
    _ = (⊤ : Y ⟶ X)°° := inf_of_le_right (recip_mono le_top)
    _ = ⊤ := by rel_step [] rfl

/-- `W ≤ ⊤ (𝟙 ⊓ ⊤ W)`: `W` factors through the coreflexive of the points it reaches (companion (6.5d), p.149); the
    modular law at `⊤`, `𝟙`, `W`. -/
theorem le_top_ran (W : X ⟶ Y) : W ≤ (⊤ : X ⟶ Y) ≫ (𝟙 Y ⊓ (⊤ : Y ⟶ X) ≫ W) :=
  calc W = ((⊤ : X ⟶ Y) ≫ 𝟙 Y) ⊓ W := by rel_step [] (inf_of_le_right (le_top (a := W)))
    _ ≤ (⊤ : X ⟶ Y) ≫ (𝟙 Y ⊓ (⊤ : X ⟶ Y)° ≫ W) := modular' _ _ _
    _ = (⊤ : X ⟶ Y) ≫ (𝟙 Y ⊓ (⊤ : Y ⟶ X) ≫ W) := by rel_step [] (recip_top (X := X) (Y := Y))

/-- A coreflexive `Q` with `⊤ ≤ ⊤ Q` is `𝟙` (companion (6.5d), p.149): the modular law, then `Q° = Q`, `Q Q = Q`. -/
theorem id_le_of_top_le {Q : Y ⟶ Y} (hQ : Q ≤ 𝟙 Y) (h : (⊤ : Y ⟶ Y) ≤ ⊤ ≫ Q) : 𝟙 Y ≤ Q :=
  calc 𝟙 Y ≤ ((⊤ : Y ⟶ Y) ≫ Q) ⊓ 𝟙 Y := le_inf (le_trans le_top h) le_rfl
    _ ≤ ((⊤ : Y ⟶ Y) ⊓ 𝟙 Y ≫ Q°) ≫ Q := modular _ _ _
    _ ≤ (𝟙 Y ≫ Q°) ≫ Q := comp_mono inf_le_right le_rfl
    _ = Q ≫ Q := by rel_step [] (corefl_recip hQ)
    _ = Q := by rel_step [] (corefl_comp_self hQ)

/-- `𝟙 ⊓ Q ⊤ ≤ Q` for a coreflexive `Q`: the modular law, then `Q° ≤ 𝟙`. -/
theorem id_inf_corefl_top_le {Q : Y ⟶ Y} (hQ : Q ≤ 𝟙 Y) : 𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y) ≤ Q :=
  calc 𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y) ≤ (Q ≫ ⊤) ⊓ 𝟙 Y := le_of_eq (inf_comm _ _)
    _ ≤ Q ≫ ((⊤ : Y ⟶ Y) ⊓ Q° ≫ 𝟙 Y) := modular' _ _ _
    _ ≤ Q ≫ Q° := by rel_step [] (inf_le_right (a := ⊤) (b := Q°))
    _ ≤ Q := by rel_step [] (recip_mono hQ)

/-- A coreflexive `Q` is the part below `𝟙` of `Q ⊤`: `Q ≤ 𝟙 ⟹ 𝟙 ⊓ Q ⊤ = Q`; `≤` is `id_inf_corefl_top_le`, `≥`
    is `Q = 𝟙 ⊓ Q 𝟙 ≤ 𝟙 ⊓ Q ⊤`. -/
theorem id_inf_corefl_top {Q : Y ⟶ Y} (hQ : Q ≤ 𝟙 Y) : 𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y) = Q :=
  calc 𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y) = (𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y)) ⊓ Q := by rel_step [] (inf_of_le_left (id_inf_corefl_top_le hQ))
    _ = (𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y)) ⊓ (𝟙 Y ⊓ Q ≫ 𝟙 Y) := by rel_step [] (inf_of_le_right hQ)
    _ = 𝟙 Y ⊓ Q ≫ 𝟙 Y := inf_of_le_right (inf_le_inf_left _ (comp_mono le_rfl le_top))
    _ = Q := by rel_step [] (inf_of_le_right hQ)

/-- A **unit** (Freyd §2.15; the terminal object of the maps): `⊤ : U ⟶ U` is below `𝟙`, so every
    `⊤ : X ⟶ U` is simple, and `⊤ : X ⟶ U` is entire, so it is the one map `X ⟶ U`. -/
structure UnitObj (U : C) : Prop where
  top_le_id : (⊤ : U ⟶ U) ≤ 𝟙 U
  top_entire (X : C) : dom (⊤ : X ⟶ U) = 𝟙 X

/-- Out of the unit `U`, `⊤ ran(e) ≤ e`: `⊤ e° ≤ ⊤ ≤ 𝟙`. -/
theorem top_comp_ran_le {U : C} (hU : UnitObj U) (e : U ⟶ Y) : (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) ≤ e :=
  calc (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) ≤ (⊤ : U ⟶ Y) ≫ e° ≫ e := comp_mono le_rfl inf_le_right
    _ ≤ e := by rel_step [] (le_trans (le_top (α := U ⟶ U) (a := ⊤ ≫ e°)) (UnitObj.top_le_id hU))

/-- `e ≤ ⊤ ran(e)`: the modular law `e = e 𝟙 ⊓ e ≤ e (𝟙 ⊓ e° e)`, then `e ≤ ⊤`. -/
theorem le_top_comp_ran {U : C} (e : U ⟶ Y) : e ≤ (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) :=
  calc e = (e ≫ 𝟙 Y) ⊓ e := by rel_step [] (inf_idem e)
    _ ≤ e ≫ (𝟙 Y ⊓ e° ≫ e) := modular' _ _ _
    _ ≤ (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) := comp_mono le_top le_rfl

/-- Out of the unit `U`, `⊤ ran(e) = e`: `≤` is `top_comp_ran_le`, `≥` is `le_top_comp_ran`. -/
theorem top_comp_ran {U : C} (hU : UnitObj U) (e : U ⟶ Y) : (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) = e :=
  calc (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) = ((⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e)) ⊓ e :=
        by rel_step [] (inf_of_le_left (top_comp_ran_le hU e))
    _ = e := inf_of_le_right (le_top_comp_ran e)

/-- `R ⊓ S ⊤ ≤ dom S R`: the modular law at `𝟙`, then `𝟙 ⊓ S ⊤ R° ≤ dom S` (`id_inf_comp_le_dom`). -/
theorem inf_comp_top_le {A B : C} (R : X ⟶ A) (S : X ⟶ B) : R ⊓ S ≫ (⊤ : B ⟶ A) ≤ dom S ≫ R :=
  calc R ⊓ S ≫ (⊤ : B ⟶ A) = (𝟙 X ≫ R) ⊓ S ≫ (⊤ : B ⟶ A) := by rel_step [] rfl
    _ ≤ (𝟙 X ⊓ (S ≫ (⊤ : B ⟶ A)) ≫ R°) ≫ R := modular _ _ _
    _ ≤ dom S ≫ R := by rel_step [] (id_inf_comp_le_dom S (⊤ ≫ R°))

/-- `dom S R ≤ R ⊓ S ⊤`: `dom S ≤ 𝟙` and `dom S ≤ S S°`, then `S° R ≤ ⊤`. -/
theorem dom_comp_le_inf_comp_top {A B : C} (R : X ⟶ A) (S : X ⟶ B) : dom S ≫ R ≤ R ⊓ S ≫ (⊤ : B ⟶ A) :=
  calc dom S ≫ R ≤ (𝟙 X ≫ R) ⊓ ((S ≫ S°) ≫ R) := le_inf (comp_mono inf_le_left le_rfl) (comp_mono inf_le_right le_rfl)
    _ ≤ R ⊓ S ≫ (⊤ : B ⟶ A) := by rel_step [] (le_top (a := S° ≫ R))

/-- `R ⊓ S ⊤ = dom S R` (freyd `inter_comp_topMor_eq_dom_comp`): `≤` is the modular law at `𝟙`, then `𝟙 ⊓ S W ≤ S S°`
    by `modular'`; `≥` is `dom S ≤ 𝟙` and `dom S ≤ S S°`. -/
theorem inf_comp_top {A B : C} (R : X ⟶ A) (S : X ⟶ B) : R ⊓ S ≫ (⊤ : B ⟶ A) = dom S ≫ R :=
  calc R ⊓ S ≫ (⊤ : B ⟶ A) = (R ⊓ S ≫ (⊤ : B ⟶ A)) ⊓ dom S ≫ R := by rel_step [] (inf_of_le_left (inf_comp_top_le R S))
    _ = dom S ≫ R := inf_of_le_right (dom_comp_le_inf_comp_top R S)

/-! #### Products (B&dM 5.1, freyd `AOP/A5_2`): `p : P ⟶ A`, `q : P ⟶ B` tabulating `⊤ : A ⟶ B`; the pair
  `⟨R, S⟩ = R p° ⊓ S q°`, and the product map `R × S` is the pair `⟨p R, q S⟩` into the target's tabulation. -/

/-- The pair `⟨R, S⟩ = R p° ⊓ S q°` into the product tabulated by `p`, `q`. -/
def pair {P A B : C} (p : P ⟶ A) (q : P ⟶ B) (R : X ⟶ A) (S : X ⟶ B) : X ⟶ P := R ≫ p° ⊓ S ≫ q°

variable {P A B P' A' B' M : C} {p : P ⟶ A} {q : P ⟶ B} {p' : P' ⟶ A'} {q' : P' ⟶ B'} {m : M ⟶ A'} {n : M ⟶ B}

omit [∀ X Y : C, OrderTop (X ⟶ Y)] in
/-- `W ⟨R, S⟩ ≤ ⟨W R, W S⟩` (B&dM p.115): composition is lax over `⊓`. -/
theorem comp_pair_le {V : C} (W : V ⟶ X) (R : X ⟶ A) (S : X ⟶ B) : W ≫ pair p q R S ≤ pair p q (W ≫ R) (W ≫ S) :=
  calc W ≫ pair p q R S ≤ W ≫ R ≫ p° ⊓ W ≫ S ≫ q° := le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)
    _ = pair p q (W ≫ R) (W ≫ S) := by rel_step [pair] rfl

omit [∀ X Y : C, OrderTop (X ⟶ Y)] in
/-- B&dM p.116: `⟨R, S⟩° ⟨U, V⟩ ≤ ⟨p R° U, q S° V⟩`; `⟨R, S⟩° ≤ p R°` and `≤ q S°`, then `comp_pair_le`. -/
theorem recip_pair_pair_le (R : X ⟶ A) (S : X ⟶ B) (U : X ⟶ A') (V : X ⟶ B') :
    (pair p q R S)° ≫ pair p' q' U V ≤ pair p' q' (p ≫ R° ≫ U) (q ≫ S° ≫ V) :=
  calc (pair p q R S)° ≫ pair p' q' U V ≤ pair p' q' ((pair p q R S)° ≫ U) ((pair p q R S)° ≫ V) := comp_pair_le _ _ _
    _ ≤ pair p' q' ((R ≫ p°)° ≫ U) ((S ≫ q°)° ≫ V) :=
      inf_le_inf (comp_mono (comp_mono (recip_mono inf_le_left) le_rfl) le_rfl)
        (comp_mono (comp_mono (recip_mono inf_le_right) le_rfl) le_rfl)
    _ = pair p' q' (p ≫ R° ≫ U) (q ≫ S° ≫ V) := by rel_step [pair] rfl


/-- **(5.6)** `⟨R, S⟩ p = dom S R`: `p` simple cancels `p°`, and `q° p = (p° q)° = ⊤`. -/
theorem pair_outl (h : Tabulates p q ⊤) (R : X ⟶ A) (S : X ⟶ B) : pair p q R S ≫ p = dom S ≫ R :=
  calc pair p q R S ≫ p = (S ≫ q° ⊓ R ≫ p°) ≫ p := by rel_step [pair] (inf_comm (R ≫ p°) (S ≫ q°))
    _ = (S ≫ q°) ≫ p ⊓ R := inf_comp_simple (Tabulates.f_simple h) _ _
    _ = R ⊓ S ≫ (p° ≫ q)° := by rel_step [] (inf_comm ((S ≫ q°) ≫ p) R)
    _ = R ⊓ S ≫ (⊤ : A ⟶ B)° := by rel_step [] (Tabulates.eq h)
    _ = R ⊓ S ≫ ⊤ := by rel_step [] (recip_top (X := A) (Y := B))
    _ = dom S ≫ R := inf_comp_top R S

/-- **(5.7)** `⟨R, S⟩ q = dom R S`, as `pair_outl` with `p° q = ⊤`. -/
theorem pair_outr (h : Tabulates p q ⊤) (R : X ⟶ A) (S : X ⟶ B) : pair p q R S ≫ q = dom R ≫ S :=
  calc pair p q R S ≫ q = (R ≫ p°) ≫ q ⊓ S := inf_comp_simple (Tabulates.g_simple h) _ _
    _ = S ⊓ R ≫ (p° ≫ q) := by rel_step [] (inf_comm ((R ≫ p°) ≫ q) S)
    _ = S ⊓ R ≫ ⊤ := by rel_step [] (Tabulates.eq h)
    _ = dom R ≫ S := inf_comp_top S R

/-- A pair of entire relations is entire: `dom ⟨R, S⟩ = dom (⟨R, S⟩ p) = dom (dom S R) = 𝟙`. -/
theorem pair_entire (h : Tabulates p q ⊤) {R : X ⟶ A} {S : X ⟶ B} (hR : dom R = 𝟙 X) (hS : dom S = 𝟙 X) :
    dom (pair p q R S) = 𝟙 X :=
  calc dom (pair p q R S) = dom (pair p q R S ≫ p) :=
        by rel_step [] (dom_comp_entire (pair p q R S) (inf_of_le_left (Tabulates.f_entire h)))
    _ = dom (dom S ≫ R) := by rel_step [] (pair_outl h R S)
    _ = dom R := by rel_step [] hS
    _ = 𝟙 X := hR

/-- A simple `T` conjugated by `g°` stays below `g g°`: `(T g°)° T g° = g (T° T) g° ≤ g g°`. -/
theorem simple_comp_recip_le {V Z : C} {T : X ⟶ Z} {g : V ⟶ Z} (hT : T° ≫ T ≤ 𝟙 Z) : (T ≫ g°)° ≫ T ≫ g° ≤ g ≫ g° :=
  calc (T ≫ g°)° ≫ T ≫ g° = g ≫ (T° ≫ T) ≫ g° := by rel_step [] rfl
    _ ≤ g ≫ g° := by rel_step [] hT

/-- A pair of simple relations is simple: `⟨R, S⟩° ⟨R, S⟩ ≤ p R° R p° ⊓ q S° S q° ≤ p p° ⊓ q q° ≤ 𝟙`; with
    `pair_entire`, a pair of maps is a map. -/
theorem pair_simple (h : Tabulates p q ⊤) {R : X ⟶ A} {S : X ⟶ B} (hR : R° ≫ R ≤ 𝟙 A) (hS : S° ≫ S ≤ 𝟙 B) :
    (pair p q R S)° ≫ pair p q R S ≤ 𝟙 P :=
  calc (pair p q R S)° ≫ pair p q R S ≤ (R ≫ p°)° ≫ R ≫ p° ⊓ (S ≫ q°)° ≫ S ≫ q° :=
        le_inf (comp_mono (recip_mono inf_le_left) inf_le_left) (comp_mono (recip_mono inf_le_right) inf_le_right)
    _ ≤ p ≫ p° ⊓ q ≫ q° := inf_le_inf (simple_comp_recip_le hR) (simple_comp_recip_le hS)
    _ ≤ 𝟙 P := Tabulates.joint h

/-- `p` is lax natural for `×`: `(R × S) p' ≤ p R` (freyd `prodMap_outl_le`), `pair_outl` then `dom ≤ 𝟙`. -/
theorem prod_outl_le (h' : Tabulates p' q' ⊤) (R : A ⟶ A') (S : B ⟶ B') :
    pair p' q' (p ≫ R) (q ≫ S) ≫ p' ≤ p ≫ R :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ p' = dom (q ≫ S) ≫ p ≫ R := pair_outl h' _ _
    _ ≤ p ≫ R := by rel_step [dom] (comp_mono (inf_le_left (a := 𝟙 P) (b := (q ≫ S) ≫ (q ≫ S)°)) (le_refl (p ≫ R)))

/-- `q` is lax natural for `×`: `(R × S) q' ≤ q S`. -/
theorem prod_outr_le (h' : Tabulates p' q' ⊤) (R : A ⟶ A') (S : B ⟶ B') :
    pair p' q' (p ≫ R) (q ≫ S) ≫ q' ≤ q ≫ S :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ q' = dom (p ≫ R) ≫ q ≫ S := pair_outr h' _ _
    _ ≤ q ≫ S := by rel_step [dom] (comp_mono (inf_le_left (a := 𝟙 P) (b := (p ≫ R) ≫ (p ≫ R)°)) (le_refl (q ≫ S)))

/-- `prod_outl_le` at an entire `S` is an equality, `(R × S) p' = p R`: `q S` is entire. -/
theorem prod_outl (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) (R : A ⟶ A') {S : B ⟶ B'} (hS : dom S = 𝟙 B) :
    pair p' q' (p ≫ R) (q ≫ S) ≫ p' = p ≫ R :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ p' = dom (q ≫ S) ≫ p ≫ R := pair_outl h' _ _
    _ = dom q ≫ p ≫ R := by rel_step [] (dom_comp_entire q hS)
    _ = p ≫ R := by rel_step [dom] (inf_of_le_left (Tabulates.g_entire h))

/-- `prod_outr_le` at an entire `R` is an equality, `(R × S) q' = q S`. -/
theorem prod_outr (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) {R : A ⟶ A'} (S : B ⟶ B') (hR : dom R = 𝟙 A) :
    pair p' q' (p ≫ R) (q ≫ S) ≫ q' = q ≫ S :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ q' = dom (p ≫ R) ≫ q ≫ S := pair_outr h' _ _
    _ = dom p ≫ q ≫ S := by rel_step [] (dom_comp_entire p hR)
    _ = q ≫ S := by rel_step [dom] (inf_of_le_left (Tabulates.f_entire h))

/-- The product of entire relations is entire: `dom (R × S) = dom ((R × S) p') = dom (dom (q S) p R) = dom p = 𝟙`. -/
theorem prod_entire (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) {R : A ⟶ A'} {S : B ⟶ B'} (hR : dom R = 𝟙 A)
    (hS : dom S = 𝟙 B) : dom (pair p' q' (p ≫ R) (q ≫ S)) = 𝟙 P :=
  calc dom (pair p' q' (p ≫ R) (q ≫ S)) = dom (pair p' q' (p ≫ R) (q ≫ S) ≫ p') :=
        by rel_step [] (dom_comp_entire (pair p' q' (p ≫ R) (q ≫ S)) (inf_of_le_left (Tabulates.f_entire h')))
    _ = dom (p ≫ R) := by rel_step [] (prod_outl h h' R hS)
    _ = dom p := by rel_step [] (dom_comp_entire p hR)
    _ = 𝟙 P := by rel_step [dom] (inf_of_le_left (Tabulates.f_entire h))

/-- The product of simple relations is simple: `(R × S)° (R × S) ≤ p' R° p° p R p'° ⊓ q' S° q° q S q'° ≤ p' p'° ⊓ q' q'°
    ≤ 𝟙`. -/
theorem prod_simple (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) {R : A ⟶ A'} {S : B ⟶ B'} (hR : R° ≫ R ≤ 𝟙 A')
    (hS : S° ≫ S ≤ 𝟙 B') : (pair p' q' (p ≫ R) (q ≫ S))° ≫ pair p' q' (p ≫ R) (q ≫ S) ≤ 𝟙 P' :=
  calc (pair p' q' (p ≫ R) (q ≫ S))° ≫ pair p' q' (p ≫ R) (q ≫ S)
      ≤ ((p ≫ R) ≫ p'°)° ≫ (p ≫ R) ≫ p'° ⊓ ((q ≫ S) ≫ q'°)° ≫ (q ≫ S) ≫ q'° :=
        le_inf (comp_mono (recip_mono inf_le_left) inf_le_left) (comp_mono (recip_mono inf_le_right) inf_le_right)
    _ ≤ p' ≫ p'° ⊓ q' ≫ q'° := inf_le_inf (simple_comp_recip_le (simple_comp (Tabulates.f_simple h) hR))
        (simple_comp_recip_le (simple_comp (Tabulates.g_simple h) hS))
    _ ≤ 𝟙 P' := Tabulates.joint h'

/-- Absorption, `≤` half: `⟨X, Y⟩ (T × U) ≤ ⟨X T, Y U⟩`, as `⟨X, Y⟩ p ≤ X` and `⟨X, Y⟩ q ≤ Y`. -/
theorem pair_comp_prod_le (h : Tabulates p q ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (T : A ⟶ A') (U : B ⟶ B') :
    pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U) ≤ pair p' q' (X' ≫ T) (Y' ≫ U) :=
  calc pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U)
      ≤ pair p q X' Y' ≫ (p ≫ T) ≫ p'° ⊓ pair p q X' Y' ≫ (q ≫ U) ≫ q'° :=
        le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)
    _ = (dom Y' ≫ X') ≫ T ≫ p'° ⊓ pair p q X' Y' ≫ (q ≫ U) ≫ q'° := by rel_step [] (pair_outl h X' Y')
    _ = (dom Y' ≫ X') ≫ T ≫ p'° ⊓ (dom X' ≫ Y') ≫ U ≫ q'° := by rel_step [] (pair_outr h X' Y')
    _ ≤ (𝟙 X ≫ X') ≫ T ≫ p'° ⊓ (𝟙 X ≫ Y') ≫ U ≫ q'° :=
        inf_le_inf (comp_mono (comp_mono inf_le_left le_rfl) le_rfl) (comp_mono (comp_mono inf_le_left le_rfl) le_rfl)
    _ = pair p' q' (X' ≫ T) (Y' ≫ U) := by rel_step [pair] rfl

/-- `T m° = p° (T × 𝟙)`: the converse of `prod_outl` at `T° × 𝟙`, with `n` entire. -/
theorem comp_recip_eq_prod_fst (h : Tabulates p q ⊤) (hM : Tabulates m n ⊤) (T : A ⟶ A') :
    T ≫ m° = p° ≫ pair m n (p ≫ T) q :=
  calc T ≫ m° = (dom n ≫ m ≫ T°)° := by rel_step [dom] (inf_of_le_left (Tabulates.g_entire hM))
    _ = (pair p q (m ≫ T°) n ≫ p)° := by rel_step [] (pair_outl h (m ≫ T°) n)
    _ = p° ≫ pair m n (p ≫ T) q := by rel_step [pair] (recip_inf ((m ≫ T°) ≫ p°) (n ≫ q°))

/-- `Y n° (T × 𝟙)° ≤ Y q°`: `(T × 𝟙) n = dom (p T) q` (`pair_outr`), and `dom ≤ 𝟙`. -/
theorem pair_prod_recip_le (hM : Tabulates m n ⊤) (Y' : X ⟶ B) (T : A ⟶ A') :
    (Y' ≫ n°) ≫ (pair m n (p ≫ T) q)° ≤ Y' ≫ q° :=
  calc (Y' ≫ n°) ≫ (pair m n (p ≫ T) q)° = Y' ≫ (pair m n (p ≫ T) q ≫ n)° := by rel_step [] rfl
    _ = Y' ≫ (dom (p ≫ T) ≫ q)° := by rel_step [] (pair_outr hM (p ≫ T) q)
    _ ≤ Y' ≫ q° := by rel_step [dom] (comp_mono (inf_le_left (a := 𝟙 P) (b := (p ≫ T) ≫ (p ≫ T)°)) (le_refl q))

/-- **(5.4)**, the `≥` half (B&dM p.115): `⟨X T, Y⟩ ≤ ⟨X, Y⟩ (T × 𝟙)`; `T m° = p° (T × 𝟙)` is the converse of
    `prod_outl` at `T° × 𝟙`, then the modular law and `(T × 𝟙) n ≤ q`. -/
theorem pair_prod_fst_ge (h : Tabulates p q ⊤) (hM : Tabulates m n ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (T : A ⟶ A') :
    pair m n (X' ≫ T) Y' ≤ pair p q X' Y' ≫ pair m n (p ≫ T) q :=
  calc pair m n (X' ≫ T) Y' = (X' ≫ p°) ≫ pair m n (p ≫ T) q ⊓ Y' ≫ n° := by rel_step [pair] (comp_recip_eq_prod_fst h hM T)
    _ ≤ (X' ≫ p° ⊓ (Y' ≫ n°) ≫ (pair m n (p ≫ T) q)°) ≫ pair m n (p ≫ T) q := modular _ _ _
    _ ≤ pair p q X' Y' ≫ pair m n (p ≫ T) q := comp_mono (inf_le_inf_left _ (pair_prod_recip_le hM Y' T)) le_rfl

/-- Absorption, `≥` half: `⟨X T, Y U⟩ ≤ ⟨X, Y⟩ (T × U)`; `T × U` factors through a product `M` of `A'`, `B` as
    `(T × 𝟙)(𝟙 × U)`, then (5.4) at `P → M` and, swapped, at `M → P'`. -/
theorem pair_comp_prod_ge (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) (hM : Tabulates m n ⊤) (X' : X ⟶ A)
    (Y' : X ⟶ B) (T : A ⟶ A') (U : B ⟶ B') :
    pair p' q' (X' ≫ T) (Y' ≫ U) ≤ pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U) :=
  calc pair p' q' (X' ≫ T) (Y' ≫ U) = pair q' p' (Y' ≫ U) (X' ≫ T) :=
        by rel_step [pair] (inf_comm ((X' ≫ T) ≫ p'°) ((Y' ≫ U) ≫ q'°))
    _ ≤ pair n m Y' (X' ≫ T) ≫ pair q' p' (n ≫ U) m :=
        pair_prod_fst_ge (Tabulates.swap hM recip_top) (Tabulates.swap h' recip_top) _ _ _
    _ = pair m n (X' ≫ T) Y' ≫ pair q' p' (n ≫ U) m := by rel_step [pair] (inf_comm (Y' ≫ n°) ((X' ≫ T) ≫ m°))
    _ = pair m n (X' ≫ T) Y' ≫ pair p' q' (m ≫ 𝟙 A') (n ≫ U) := by rel_step [pair] (inf_comm ((n ≫ U) ≫ q'°) (m ≫ p'°))
    _ ≤ (pair p q X' Y' ≫ pair m n (p ≫ T) q) ≫ pair p' q' (m ≫ 𝟙 A') (n ≫ U) :=
        comp_mono (pair_prod_fst_ge h hM _ _ _) le_rfl
    _ ≤ pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U) := by rel_step [] (pair_comp_prod_le (p' := p') (q' := q') hM (p ≫ T) q (𝟙 A') U)

/-- **(5.3)** Absorption (B&dM p.114): `⟨X, Y⟩ (T × U) = ⟨X T, Y U⟩`; `≤` is `pair_comp_prod_le`, `≥` is `pair_comp_prod_ge`. -/
theorem pair_comp_prod (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) (hM : Tabulates m n ⊤) (X' : X ⟶ A)
    (Y' : X ⟶ B) (T : A ⟶ A') (U : B ⟶ B') :
    pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U) = pair p' q' (X' ≫ T) (Y' ≫ U) :=
  calc pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U)
      = (pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U)) ⊓ pair p' q' (X' ≫ T) (Y' ≫ U) :=
        by rel_step [] (inf_of_le_left (pair_comp_prod_le (p' := p') (q' := q') h X' Y' T U))
    _ = pair p' q' (X' ≫ T) (Y' ≫ U) := inf_of_le_right (pair_comp_prod_ge h h' hM X' Y' T U)

/-- `⟨R, S⟩ ⟨q, p⟩ = ⟨S, R⟩`: the swap exchanges the components of a pair; `⟨R, S⟩` read over the swapped
    tabulation `(q, p)` is `⟨S, R⟩` there (`⊓` commutes), then absorption (5.3) at `𝟙 × 𝟙`. -/
theorem pair_swap {Q : C} {s : Q ⟶ B} {t : Q ⟶ A} (h : Tabulates p q ⊤) (h' : Tabulates s t ⊤) (R : X ⟶ A)
    (S : X ⟶ B) : pair p q R S ≫ pair s t q p = pair s t S R :=
  calc pair p q R S ≫ pair s t q p = pair q p S R ≫ pair s t (q ≫ 𝟙 B) (p ≫ 𝟙 A) := by
        rel_step [pair] (inf_comm (R ≫ p°) (S ≫ q°))
    _ = pair s t (S ≫ 𝟙 B) (R ≫ 𝟙 A) := pair_comp_prod (Tabulates.swap h recip_top) h' h' S R (𝟙 B) (𝟙 A)
    _ = pair s t S R := by rel_step [] rfl

/-- `⟨p, q⟩ = 𝟙`: the projections pair to the identity, `≤` joint monic, `≥` both entire. -/
theorem pair_self (h : Tabulates p q ⊤) : pair p q p q = 𝟙 P :=
  calc pair p q p q = pair p q p q ⊓ 𝟙 P := by rel_step [pair] (inf_of_le_left (Tabulates.joint h))
    _ = 𝟙 P := inf_of_le_right (le_inf (Tabulates.f_entire h) (Tabulates.g_entire h))

omit [∀ X Y : C, OrderTop (X ⟶ Y)] in
/-- A simple `W` distributes over the pair: `W ⟨R, S⟩ = ⟨W R, W S⟩`, `comp_pair_le` as an equality. -/
theorem simple_comp_pair {V : C} {W : V ⟶ X} (hW : W° ≫ W ≤ 𝟙 X) (R : X ⟶ A) (S : X ⟶ B) :
    W ≫ pair p q R S = pair p q (W ≫ R) (W ≫ S) :=
  calc W ≫ pair p q R S = W ≫ R ≫ p° ⊓ W ≫ S ≫ q° := simple_comp_inf hW _ _
    _ = pair p q (W ≫ R) (W ≫ S) := by rel_step [pair] rfl

section Assoc
variable {A₁ A₂ A₃ L₁ L R₁ R B₁ B₂ B₃ L₁' L' R₁' R' : C} {l₁ : L₁ ⟶ A₁} {l₂ : L₁ ⟶ A₂} {u : L ⟶ L₁} {v : L ⟶ A₃}
  {r₁ : R₁ ⟶ A₂} {r₂ : R₁ ⟶ A₃} {s : R ⟶ A₁} {t : R ⟶ R₁} {l₁' : L₁' ⟶ B₁} {l₂' : L₁' ⟶ B₂} {u' : L' ⟶ L₁'}
  {v' : L' ⟶ B₃} {r₁' : R₁' ⟶ B₂} {r₂' : R₁' ⟶ B₃} {s' : R' ⟶ B₁} {t' : R' ⟶ R₁'}

/-- The reassociation `assocr = ⟨π₁π₁, ⟨π₁π₂, π₂⟩⟩ : (A₁ × A₂) × A₃ ⟶ A₁ × (A₂ × A₃)` (B&dM p.42), the products
    tabulated by `l₁ l₂` (`L₁`), `u v` (`L`), `r₁ r₂` (`R₁`), `s t` (`R`). -/
def assocr (l₁ : L₁ ⟶ A₁) (l₂ : L₁ ⟶ A₂) (u : L ⟶ L₁) (v : L ⟶ A₃) (r₁ : R₁ ⟶ A₂) (r₂ : R₁ ⟶ A₃) (s : R ⟶ A₁)
    (t : R ⟶ R₁) : L ⟶ R := pair s t (u ≫ l₁) (pair r₁ r₂ (u ≫ l₂) v)

/-- Its inverse `assocl = ⟨⟨π₁, π₂π₁⟩, π₂π₂⟩ : A₁ × (A₂ × A₃) ⟶ (A₁ × A₂) × A₃`: `assocr` at the swapped tabulations. -/
def assocl (l₁ : L₁ ⟶ A₁) (l₂ : L₁ ⟶ A₂) (u : L ⟶ L₁) (v : L ⟶ A₃) (r₁ : R₁ ⟶ A₂) (r₂ : R₁ ⟶ A₃) (s : R ⟶ A₁)
    (t : R ⟶ R₁) : R ⟶ L := pair u v (pair l₁ l₂ s (t ≫ r₁)) (t ≫ r₂)

/-- `assocr` at the swapped tabulations is `assocl`: the same two pairs, each meet taken in the other order. -/
theorem assocr_swap : assocr r₂ r₁ t s l₂ l₁ v u = assocl l₁ l₂ u v r₁ r₂ s t :=
  calc assocr r₂ r₁ t s l₂ l₁ v u = pair u v (pair l₂ l₁ (t ≫ r₁) s) (t ≫ r₂) := inf_comm _ _
    _ = assocl l₁ l₂ u v r₁ r₂ s t := by rel_step [assocl, pair] (inf_comm ((t ≫ r₁) ≫ l₂°) (s ≫ l₁°))

/-- A composite of entire relations is entire: `dom (f g) = dom f = 𝟙`. -/
theorem dom_comp_of_id {V W : C} {f : V ⟶ W} {g : W ⟶ A₁} (hf : dom f = 𝟙 V) (hg : dom g = 𝟙 W) : dom (f ≫ g) = 𝟙 V :=
  calc dom (f ≫ g) = dom f := dom_comp_entire f hg
    _ = 𝟙 V := hf

/-- `assocr`'s first leg: `assocr s = dom ⟨u l₂, v⟩ u l₁ = u l₁`, the pair of entire legs being entire. -/
theorem assocr_comp_fst (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤) (hR₁ : Tabulates r₁ r₂ ⊤)
    (hR : Tabulates s t ⊤) : assocr l₁ l₂ u v r₁ r₂ s t ≫ s = u ≫ l₁ :=
  calc assocr l₁ l₂ u v r₁ r₂ s t ≫ s = dom (pair r₁ r₂ (u ≫ l₂) v) ≫ u ≫ l₁ := pair_outl hR _ _
    _ = u ≫ l₁ := by rel_step [] (pair_entire hR₁ (dom_comp_of_id (inf_of_le_left (Tabulates.f_entire hL))
        (inf_of_le_left (Tabulates.g_entire hL₁))) (inf_of_le_left (Tabulates.g_entire hL)))

/-- `assocr`'s second leg: `assocr t = dom (u l₁) ⟨u l₂, v⟩ = ⟨u l₂, v⟩`. -/
theorem assocr_comp_snd (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤) (hR : Tabulates s t ⊤) :
    assocr l₁ l₂ u v r₁ r₂ s t ≫ t = pair r₁ r₂ (u ≫ l₂) v :=
  calc assocr l₁ l₂ u v r₁ r₂ s t ≫ t = dom (u ≫ l₁) ≫ pair r₁ r₂ (u ≫ l₂) v := pair_outr hR _ _
    _ = pair r₁ r₂ (u ≫ l₂) v := by rel_step [] (dom_comp_of_id (inf_of_le_left (Tabulates.f_entire hL))
        (inf_of_le_left (Tabulates.f_entire hL₁)))

/-- `assocr assocl = 𝟙`: `assocr` is simple, so it distributes over `assocl`'s pairs (`simple_comp_pair`); its legs
    (`assocr_comp_fst`, `assocr_comp_snd`, then `pair_outl`, `pair_outr`) read `⟨u l₁, u l₂⟩` and `v`; then `u` out of
    the inner pair and `pair_self` twice. -/
theorem assocr_assocl (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤) (hR₁ : Tabulates r₁ r₂ ⊤)
    (hR : Tabulates s t ⊤) : assocr l₁ l₂ u v r₁ r₂ s t ≫ assocl l₁ l₂ u v r₁ r₂ s t = 𝟙 L :=
  calc assocr l₁ l₂ u v r₁ r₂ s t ≫ assocl l₁ l₂ u v r₁ r₂ s t
      = pair u v (assocr l₁ l₂ u v r₁ r₂ s t ≫ pair l₁ l₂ s (t ≫ r₁)) (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₂) :=
        simple_comp_pair (pair_simple hR (simple_comp (Tabulates.f_simple hL) (Tabulates.f_simple hL₁)) (pair_simple hR₁ (simple_comp (Tabulates.f_simple hL) (Tabulates.g_simple hL₁)) (Tabulates.g_simple hL))) _ _
    _ = pair u v (pair l₁ l₂ (assocr l₁ l₂ u v r₁ r₂ s t ≫ s) (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₁)) (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₂) :=
        by rel_step [] (simple_comp_pair (pair_simple hR (simple_comp (Tabulates.f_simple hL) (Tabulates.f_simple hL₁)) (pair_simple hR₁ (simple_comp (Tabulates.f_simple hL) (Tabulates.g_simple hL₁)) (Tabulates.g_simple hL))) (p := l₁) (q := l₂) s (t ≫ r₁))
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₁)) (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₂) := by rel_step [] (assocr_comp_fst hL₁ hL hR₁ hR)
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (pair r₁ r₂ (u ≫ l₂) v ≫ r₁)) (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₂) :=
        by rel_step [] (assocr_comp_snd (r₁ := r₁) (r₂ := r₂) hL₁ hL hR)
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (pair r₁ r₂ (u ≫ l₂) v ≫ r₁)) (pair r₁ r₂ (u ≫ l₂) v ≫ r₂) :=
        by rel_step [] (assocr_comp_snd (r₁ := r₁) (r₂ := r₂) hL₁ hL hR)
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (dom v ≫ u ≫ l₂)) (pair r₁ r₂ (u ≫ l₂) v ≫ r₂) := by rel_step [] (pair_outl hR₁ (u ≫ l₂) v)
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (dom v ≫ u ≫ l₂)) (dom (u ≫ l₂) ≫ v) := by rel_step [] (pair_outr hR₁ (u ≫ l₂) v)
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (u ≫ l₂)) (dom (u ≫ l₂) ≫ v) := by rel_step [dom] (inf_of_le_left (Tabulates.g_entire hL))
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (u ≫ l₂)) v := by rel_step [] (dom_comp_of_id (inf_of_le_left (Tabulates.f_entire hL))
        (inf_of_le_left (Tabulates.g_entire hL₁)))
    _ = pair u v (u ≫ pair l₁ l₂ l₁ l₂) v := by rel_step [] (simple_comp_pair (p := l₁) (q := l₂) (Tabulates.f_simple hL) l₁ l₂)
    _ = pair u v u v := by rel_step [] (pair_self hL₁)
    _ = 𝟙 L := pair_self hL

/-- `assocl assocr = 𝟙`: `assocr_assocl` at the swapped tabulations, where `assocr` is `assocl` with the pairs' legs
    exchanged. -/
theorem assocl_assocr (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤) (hR₁ : Tabulates r₁ r₂ ⊤)
    (hR : Tabulates s t ⊤) : assocl l₁ l₂ u v r₁ r₂ s t ≫ assocr l₁ l₂ u v r₁ r₂ s t = 𝟙 R :=
  calc assocl l₁ l₂ u v r₁ r₂ s t ≫ assocr l₁ l₂ u v r₁ r₂ s t = assocr r₂ r₁ t s l₂ l₁ v u ≫ assocr l₁ l₂ u v r₁ r₂ s t := by rel_step [] (assocr_swap (l₁ := l₁) (l₂ := l₂) (u := u) (v := v) (r₁ := r₁) (r₂ := r₂) (s := s) (t := t))
    _ = assocr r₂ r₁ t s l₂ l₁ v u ≫ assocl r₂ r₁ t s l₂ l₁ v u := by rel_step [] (assocr_swap (l₁ := r₂) (l₂ := r₁) (u := t) (v := s) (r₁ := l₂) (r₂ := l₁) (s := v) (t := u))
    _ = 𝟙 R := assocr_assocl (Tabulates.swap hR₁ recip_top) (Tabulates.swap hR recip_top)
        (Tabulates.swap hL₁ recip_top) (Tabulates.swap hL recip_top)

/-- The first leg of `((F × G) × H)` through `assocr`'s first projection: `prod_outl_le` at `L'`, then at `L₁'`. -/
theorem prod_outl_outl_le (hL₁' : Tabulates l₁' l₂' ⊤) (hL' : Tabulates u' v' ⊤) (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂)
    (H : A₃ ⟶ B₃) : pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₁' ≤ u ≫ l₁ ≫ F :=
  calc pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₁' = (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u') ≫ l₁' := by rel_step [] rfl
    _ ≤ (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) ≫ l₁' := comp_mono (prod_outl_le hL' _ _) le_rfl
    _ = u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G) ≫ l₁' := by rel_step [] rfl
    _ ≤ u ≫ l₁ ≫ F := comp_mono le_rfl (prod_outl_le hL₁' _ _)

/-- The second leg of `((F × G) × H)` through `assocr`'s middle projection: `prod_outl_le` at `L'`, then
    `prod_outr_le` at `L₁'`. -/
theorem prod_outl_outr_le (hL₁' : Tabulates l₁' l₂' ⊤) (hL' : Tabulates u' v' ⊤) (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂)
    (H : A₃ ⟶ B₃) : pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₂' ≤ u ≫ l₂ ≫ G :=
  calc pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₂' = (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u') ≫ l₂' := by rel_step [] rfl
    _ ≤ (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) ≫ l₂' := comp_mono (prod_outl_le hL' _ _) le_rfl
    _ = u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G) ≫ l₂' := by rel_step [] rfl
    _ ≤ u ≫ l₂ ≫ G := comp_mono le_rfl (prod_outr_le hL₁' _ _)

/-- `assocr` is lax natural for `×`: `((F × G) × H) assocr ≤ assocr (F × (G × H))`. `comp_pair_le` twice, the legs
    (`prod_outl_outl_le`, `prod_outl_outr_le`, `prod_outr_le`), then absorption (5.3) backwards, inner and outer
    (through the middle products `K`, `K₁`). -/
theorem assocr_nat_le {K K₁ : C} {k₁ : K ⟶ B₁} {k₂ : K ⟶ R₁} {j₁ : K₁ ⟶ B₂} {j₂ : K₁ ⟶ A₃}
    (hR₁ : Tabulates r₁ r₂ ⊤) (hR : Tabulates s t ⊤) (hL₁' : Tabulates l₁' l₂' ⊤) (hL' : Tabulates u' v' ⊤)
    (hR₁' : Tabulates r₁' r₂' ⊤) (hR' : Tabulates s' t' ⊤) (hK : Tabulates k₁ k₂ ⊤) (hK₁ : Tabulates j₁ j₂ ⊤)
    (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂) (H : A₃ ⟶ B₃) :
    pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' ≤ assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
  calc pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t'
      ≤ pair s' t' (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₁') (pair r₁' r₂' (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₂') (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ v')) :=
        le_trans (comp_pair_le _ _ _) (inf_le_inf_left _ (comp_mono (comp_pair_le _ _ _) le_rfl))
    _ ≤ pair s' t' (u ≫ l₁ ≫ F) (pair r₁' r₂' (u ≫ l₂ ≫ G) (v ≫ H)) :=
        inf_le_inf (comp_mono (prod_outl_outl_le hL₁' hL' F G H) le_rfl)
          (comp_mono (inf_le_inf (comp_mono (prod_outl_outr_le hL₁' hL' F G H) le_rfl)
            (comp_mono (prod_outr_le hL' _ _) le_rfl)) le_rfl)
    _ = pair s' t' (u ≫ l₁ ≫ F) (pair r₁ r₂ (u ≫ l₂) v ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
        by rel_step [] (pair_comp_prod hR₁ hR₁' hK₁ (u ≫ l₂) v G H)
    _ = assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
        by rel_step [assocr] (pair_comp_prod hR hR' hK (u ≫ l₁) (pair r₁ r₂ (u ≫ l₂) v) F (pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)))

/-- `assocr` is lax natural the other way: `assocr (F × (G × H)) ≤ ((F × G) × H) assocr`, conjugating by the
    isomorphism: `assocr (F × (G × H)) = assocr (F × (G × H)) assocl assocr`, `assocr_nat_le` at the swapped
    tabulations is `(F × (G × H)) assocl ≤ assocl ((F × G) × H)`, and `assocr assocl = 𝟙`. -/
theorem assocr_nat_ge {K₂ K₃ : C} {k₃ : K₂ ⟶ B₃} {k₄ : K₂ ⟶ L₁} {j₃ : K₃ ⟶ B₂} {j₄ : K₃ ⟶ A₁}
    (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤) (hR₁ : Tabulates r₁ r₂ ⊤) (hR : Tabulates s t ⊤)
    (hL₁' : Tabulates l₁' l₂' ⊤) (hL' : Tabulates u' v' ⊤) (hR₁' : Tabulates r₁' r₂' ⊤) (hR' : Tabulates s' t' ⊤)
    (hK₂ : Tabulates k₃ k₄ ⊤) (hK₃ : Tabulates j₃ j₄ ⊤) (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂) (H : A₃ ⟶ B₃) :
    assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) ≤ pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' :=
  calc assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H))
      = assocr l₁ l₂ u v r₁ r₂ s t ≫ pair t' s' (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) (s ≫ F) :=
        by rel_step [pair] (inf_comm ((s ≫ F) ≫ s'°) ((t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) ≫ t'°))
    _ = assocr l₁ l₂ u v r₁ r₂ s t ≫ pair t' s' (t ≫ pair r₂' r₁' (r₂ ≫ H) (r₁ ≫ G)) (s ≫ F) :=
        by rel_step [pair] (inf_comm ((r₁ ≫ G) ≫ r₁'°) ((r₂ ≫ H) ≫ r₂'°))
    _ = assocr l₁ l₂ u v r₁ r₂ s t ≫ (pair t' s' (t ≫ pair r₂' r₁' (r₂ ≫ H) (r₁ ≫ G)) (s ≫ F) ≫ assocr r₂' r₁' t' s' l₂' l₁' v' u') ≫ assocl r₂' r₁' t' s' l₂' l₁' v' u' :=
        by rel_step [] (assocr_assocl (Tabulates.swap hR₁' recip_top) (Tabulates.swap hR' recip_top)
          (Tabulates.swap hL₁' recip_top) (Tabulates.swap hL' recip_top))
    _ ≤ assocr l₁ l₂ u v r₁ r₂ s t ≫ (assocr r₂ r₁ t s l₂ l₁ v u ≫ pair v' u' (v ≫ H) (u ≫ pair l₂' l₁' (l₂ ≫ G) (l₁ ≫ F))) ≫ assocl r₂' r₁' t' s' l₂' l₁' v' u' :=
        comp_mono le_rfl (comp_mono (assocr_nat_le (Tabulates.swap hL₁ recip_top) (Tabulates.swap hL recip_top)
          (Tabulates.swap hR₁' recip_top) (Tabulates.swap hR' recip_top) (Tabulates.swap hL₁' recip_top)
          (Tabulates.swap hL' recip_top) hK₂ hK₃ H G F) le_rfl)
    _ = assocr l₁ l₂ u v r₁ r₂ s t ≫ assocl l₁ l₂ u v r₁ r₂ s t ≫ pair v' u' (v ≫ H) (u ≫ pair l₂' l₁' (l₂ ≫ G) (l₁ ≫ F)) ≫ assocl r₂' r₁' t' s' l₂' l₁' v' u' :=
        by rel_step [] (assocr_swap (l₁ := l₁) (l₂ := l₂) (u := u) (v := v) (r₁ := r₁) (r₂ := r₂) (s := s) (t := t))
    _ = pair v' u' (v ≫ H) (u ≫ pair l₂' l₁' (l₂ ≫ G) (l₁ ≫ F)) ≫ assocl r₂' r₁' t' s' l₂' l₁' v' u' := by rel_step [] (assocr_assocl hL₁ hL hR₁ hR)
    _ = pair v' u' (v ≫ H) (u ≫ pair l₂' l₁' (l₂ ≫ G) (l₁ ≫ F)) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' := by rel_step [] (assocr_swap (l₁ := r₂') (l₂ := r₁') (u := t') (v := s') (r₁ := l₂') (r₂ := l₁') (s := v') (t := u'))
    _ = pair u' v' (u ≫ pair l₂' l₁' (l₂ ≫ G) (l₁ ≫ F)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' :=
        by rel_step [pair] (inf_comm ((v ≫ H) ≫ v'°) ((u ≫ pair l₂' l₁' (l₂ ≫ G) (l₁ ≫ F)) ≫ u'°))
    _ = pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' := by rel_step [pair] (inf_comm ((l₂ ≫ G) ≫ l₂'°) ((l₁ ≫ F) ≫ l₁'°))

/-- **Naturality of `assocr`**: `((F × G) × H) assocr = assocr (F × (G × H))`; `≤` is `assocr_nat_le`, `≥`
    `assocr_nat_ge`. -/
theorem assocr_nat {K K₁ K₂ K₃ : C} {k₁ : K ⟶ B₁} {k₂ : K ⟶ R₁} {j₁ : K₁ ⟶ B₂} {j₂ : K₁ ⟶ A₃} {k₃ : K₂ ⟶ B₃}
    {k₄ : K₂ ⟶ L₁} {j₃ : K₃ ⟶ B₂} {j₄ : K₃ ⟶ A₁} (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤)
    (hR₁ : Tabulates r₁ r₂ ⊤) (hR : Tabulates s t ⊤) (hL₁' : Tabulates l₁' l₂' ⊤) (hL' : Tabulates u' v' ⊤)
    (hR₁' : Tabulates r₁' r₂' ⊤) (hR' : Tabulates s' t' ⊤) (hK : Tabulates k₁ k₂ ⊤) (hK₁ : Tabulates j₁ j₂ ⊤)
    (hK₂ : Tabulates k₃ k₄ ⊤) (hK₃ : Tabulates j₃ j₄ ⊤) (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂) (H : A₃ ⟶ B₃) :
    pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' = assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
  calc pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' = (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t') ⊓ assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
        by rel_step [] (inf_of_le_left (assocr_nat_le (l₁ := l₁) (l₂ := l₂) (u := u) (v := v) hR₁ hR hL₁' hL' hR₁' hR' hK hK₁ F G H))
    _ = assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) := inf_of_le_right (assocr_nat_ge hL₁ hL hR₁ hR hL₁' hL' hR₁' hR' hK₂ hK₃ F G H)

end Assoc

/-- The diagonal's first leg: `⟨𝟙, 𝟙⟩ d₁ = dom 𝟙 𝟙 = 𝟙`. -/
theorem pair_id_outl {Z D : C} {d₁ d₂ : D ⟶ Z} (hD : Tabulates d₁ d₂ ⊤) : pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ d₁ = 𝟙 Z :=
  calc pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ d₁ = dom (𝟙 Z) ≫ 𝟙 Z := pair_outl hD _ _
    _ = 𝟙 Z := by rel_step [dom] (inf_idem (𝟙 Z))

/-- The diagonal's second leg: `⟨𝟙, 𝟙⟩ d₂ = dom 𝟙 𝟙 = 𝟙`. -/
theorem pair_id_outr {Z D : C} {d₁ d₂ : D ⟶ Z} (hD : Tabulates d₁ d₂ ⊤) : pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ d₂ = 𝟙 Z :=
  calc pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ d₂ = dom (𝟙 Z) ≫ 𝟙 Z := pair_outr hD _ _
    _ = 𝟙 Z := by rel_step [dom] (inf_idem (𝟙 Z))

/-- `𝟙` is simple: `𝟙° 𝟙 = 𝟙`. -/
theorem id_simple : (𝟙 X)° ≫ 𝟙 X ≤ 𝟙 X :=
  calc (𝟙 X)° ≫ 𝟙 X = 𝟙 X := by rel_step [] rfl
    _ ≤ 𝟙 X := le_rfl

/-- A simple `f` cancels on the right of `W f°`: `(W f°) f°° = W (f° f) ≤ W`. -/
theorem comp_recip_recip_le {V Z : C} (W : V ⟶ Y) {f : Z ⟶ Y} (hf : f° ≫ f ≤ 𝟙 Y) : (W ≫ f°) ≫ f°° ≤ W :=
  calc (W ≫ f°) ≫ f°° = W ≫ f° ≫ f := by rel_step [] rfl
    _ ≤ W := by rel_step [] hf

/-- Cancellation, `≤` half: `⟨X, Y⟩ ⟨R, S⟩° ≤ X p° p R° ⊓ Y q° q S° ≤ X R° ⊓ Y S°`, `p`, `q` simple. -/
theorem pair_recip_pair_le {Z : C} (h : Tabulates p q ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (R : Z ⟶ A) (S : Z ⟶ B) :
    pair p q X' Y' ≫ (pair p q R S)° ≤ X' ≫ R° ⊓ Y' ≫ S° :=
  calc pair p q X' Y' ≫ (pair p q R S)° ≤ (X' ≫ p°) ≫ (R ≫ p°)° ⊓ (Y' ≫ q°) ≫ (S ≫ q°)° :=
        le_inf (comp_mono inf_le_left (recip_mono inf_le_left)) (comp_mono inf_le_right (recip_mono inf_le_right))
    _ = X' ≫ (p° ≫ p) ≫ R° ⊓ Y' ≫ (q° ≫ q) ≫ S° := by rel_step [] rfl
    _ ≤ X' ≫ 𝟙 A ≫ R° ⊓ Y' ≫ 𝟙 B ≫ S° :=
        inf_le_inf (comp_mono le_rfl (comp_mono (Tabulates.f_simple h) le_rfl))
          (comp_mono le_rfl (comp_mono (Tabulates.g_simple h) le_rfl))
    _ = X' ≫ R° ⊓ Y' ≫ S° := by rel_step [] rfl

/-- Cancellation, `≥` half (freyd `RelProd.pair_recip_pair`): `⟨R, S⟩ ≥ Δ (R × S)` for the diagonal `Δ = ⟨𝟙, 𝟙⟩` into
    `D`, absorption (5.3) turns `⟨X, Y⟩ (R° × S°)` into `⟨X R°, Y S°⟩`, and `Δ` simple distributes `Δ°` over the meet. -/
theorem pair_recip_pair_ge {Z D N : C} {d₁ d₂ : D ⟶ Z} {k : N ⟶ Z} {l : N ⟶ B} (h : Tabulates p q ⊤)
    (hD : Tabulates d₁ d₂ ⊤) (hN : Tabulates k l ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (R : Z ⟶ A) (S : Z ⟶ B) :
    X' ≫ R° ⊓ Y' ≫ S° ≤ pair p q X' Y' ≫ (pair p q R S)° :=
  calc X' ≫ R° ⊓ Y' ≫ S° = ((X' ≫ R°) ≫ d₁°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° ⊓ Y' ≫ S° := by rel_step [] (pair_id_outl hD)
    _ = ((X' ≫ R°) ≫ d₁°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° ⊓ ((Y' ≫ S°) ≫ d₂°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° := by rel_step [] (pair_id_outr hD)
    _ ≤ ((X' ≫ R°) ≫ d₁° ⊓ (((Y' ≫ S°) ≫ d₂°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))°°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° := modular _ _ _
    _ ≤ ((X' ≫ R°) ≫ d₁° ⊓ (Y' ≫ S°) ≫ d₂°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° :=
        comp_mono (inf_le_inf_left _ (comp_recip_recip_le _ (pair_simple hD id_simple id_simple))) le_rfl
    _ = (pair p q X' Y' ≫ pair d₁ d₂ (p ≫ R°) (q ≫ S°)) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° := by rel_step [pair] (pair_comp_prod h hD hN X' Y' R° S°)
    _ = pair p q X' Y' ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ pair p q (d₁ ≫ R) (d₂ ≫ S))° :=
        by rel_step [pair] (recip_inf ((d₁ ≫ R) ≫ p°) ((d₂ ≫ S) ≫ q°))
    _ ≤ pair p q X' Y' ≫ (pair p q (𝟙 Z ≫ R) (𝟙 Z ≫ S))° :=
        comp_mono le_rfl (recip_mono (pair_comp_prod_le hD (𝟙 Z) (𝟙 Z) R S))
    _ = pair p q X' Y' ≫ (pair p q R S)° := by rel_step [] rfl

/-- **(5.8)** Cancellation (B&dM p.116): `⟨X, Y⟩ ⟨R, S⟩° = X R° ⊓ Y S°`; `≤` is `pair_recip_pair_le`, `≥`
    `pair_recip_pair_ge`. -/
theorem pair_recip_pair {Z D N : C} {d₁ d₂ : D ⟶ Z} {k : N ⟶ Z} {l : N ⟶ B} (h : Tabulates p q ⊤)
    (hD : Tabulates d₁ d₂ ⊤) (hN : Tabulates k l ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (R : Z ⟶ A) (S : Z ⟶ B) :
    pair p q X' Y' ≫ (pair p q R S)° = X' ≫ R° ⊓ Y' ≫ S° :=
  calc pair p q X' Y' ≫ (pair p q R S)° = pair p q X' Y' ≫ (pair p q R S)° ⊓ (X' ≫ R° ⊓ Y' ≫ S°) :=
        by rel_step [] (inf_of_le_left (pair_recip_pair_le h X' Y' R S))
    _ = X' ≫ R° ⊓ Y' ≫ S° := inf_of_le_right (pair_recip_pair_ge h hD hN X' Y' R S)

end Allegory

namespace DistributiveAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, DistribLattice (X ⟶ Y)] [∀ X Y : C, OrderBot (X ⟶ Y)]
  [DistributiveAllegory C] {S X Y P A B : C} {i : X ⟶ S} {j : Y ⟶ S} {p : P ⟶ A} {q : P ⟶ B}
open Allegory

/-- The exchange law of junction and pair (B&dM Ex 5.13, the abides law): `[⟨R₁, S₁⟩, ⟨R₂, S₂⟩] = ⟨[R₁, R₂], [S₁, S₂]⟩`;
    the pair is the junction of its two arms (`junc_eta`), an injection is simple and so enters the pair, and picks
    its arm of each junction. -/
theorem junc_pair (h : IsCoproduct i j) (R₁ : X ⟶ A) (S₁ : X ⟶ B) (R₂ : Y ⟶ A) (S₂ : Y ⟶ B) :
    junc i j (pair p q R₁ S₁) (pair p q R₂ S₂) = pair p q (junc i j R₁ R₂) (junc i j S₁ S₂) :=
  calc junc i j (pair p q R₁ S₁) (pair p q R₂ S₂)
        = junc i j (pair p q (i ≫ junc i j R₁ R₂) S₁) (pair p q R₂ S₂) := by rel_step [] (inl_junc h R₁ R₂)
    _ = junc i j (pair p q (i ≫ junc i j R₁ R₂) (i ≫ junc i j S₁ S₂)) (pair p q R₂ S₂) := by
        rel_step [] (inl_junc h S₁ S₂)
    _ = junc i j (pair p q (i ≫ junc i j R₁ R₂) (i ≫ junc i j S₁ S₂)) (pair p q (j ≫ junc i j R₁ R₂) S₂) := by
        rel_step [] (inr_junc h R₁ R₂)
    _ = junc i j (pair p q (i ≫ junc i j R₁ R₂) (i ≫ junc i j S₁ S₂))
          (pair p q (j ≫ junc i j R₁ R₂) (j ≫ junc i j S₁ S₂)) := by rel_step [] (inr_junc h S₁ S₂)
    _ = junc i j (i ≫ pair p q (junc i j R₁ R₂) (junc i j S₁ S₂))
          (pair p q (j ≫ junc i j R₁ R₂) (j ≫ junc i j S₁ S₂)) := by
        rel_step [] (simple_comp_pair (p := p) (q := q) (IsCoproduct.inl_simple h) (junc i j R₁ R₂) (junc i j S₁ S₂))
    _ = junc i j (i ≫ pair p q (junc i j R₁ R₂) (junc i j S₁ S₂)) (j ≫ pair p q (junc i j R₁ R₂) (junc i j S₁ S₂)) := by
        rel_step [] (simple_comp_pair (p := p) (q := q) (IsCoproduct.inl_simple (IsCoproduct.swap h)) (junc i j R₁ R₂)
          (junc i j S₁ S₂))
    _ = pair p q (junc i j R₁ R₂) (junc i j S₁ S₂) := by rel_step [] (junc_eta h (pair p q (junc i j R₁ R₂) (junc i j S₁ S₂)))

end DistributiveAllegory

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [∀ X Y : C, OrderTop (X ⟶ Y)]
  [DivisionAllegory C] {X Y : C}
open Allegory

/-- **Inductive** (B&dM p.146): `R : X ⟶ X` is inductive when every `Z : W ⟶ X` with `Z / R ≤ Z` is `⊤`. `⊤` is the
    hom-sets' `OrderTop`, an instance argument beside their lattice, since `DivisionAllegory` names no top. -/
def Inductive (R : X ⟶ X) : Prop := ∀ {W : C} (Z : W ⟶ X), Z / R ≤ Z → ⊤ ≤ Z

/-- **Ex 6.13** (companion (6.5a), p.147), the test step: `R R ≤ S R` and `Z / R ≤ Z` make `Z / R` pass the test for
    `S`: two units of `(· R) ⊣ (· / R)`, `h`, the counits of `· / S` and `· / R`, then `hZ`. -/
theorem rdiv_rdiv_le_of_comp_le {R S : X ⟶ X} (h : R ≫ R ≤ S ≫ R) {W : C} {Z : W ⟶ X} (hZ : Z / R ≤ Z) :
    Z / R / S ≤ Z / R :=
  calc Z / R / S ≤ ((Z / R / S) ≫ R) / R := GaloisConnection.le_u_l (galois_rdiv R) (Z / R / S)
    _ ≤ (((Z / R / S) ≫ R) ≫ R) / R / R := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv R) ((Z / R / S) ≫ R))
    _ ≤ ((Z / R / S) ≫ S ≫ R) / R / R := by rel_step [] h
    _ ≤ ((Z / R) ≫ R) / R / R := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv S) (Z / R))
    _ ≤ Z / R / R := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv R) Z)
    _ ≤ Z / R := by rel_step [] hZ

/-- **Ex 6.13** (companion (6.5a), p.147): `S` inductive and `R R ≤ S R` make `R` inductive, `Inductive R` unfolded:
    `Z / R` passes the test for `S` (`rdiv_rdiv_le_of_comp_le`), then `hZ`. -/
theorem inductive_of_comp_le {R S : X ⟶ X} (hS : Inductive S) (h : R ≫ R ≤ S ≫ R) {W : C} (Z : W ⟶ X)
    (hZ : Z / R ≤ Z) : ⊤ ≤ Z :=
  calc ⊤ ≤ Z / R := hS (Z / R) (rdiv_rdiv_le_of_comp_le h hZ)
    _ ≤ Z := hZ

/-- **Ex 6.13**, corollary (p.147), the test step: `R ≤ S` and `Z / R ≤ Z` give `Z / S ≤ Z`: the unit of
    `(· R) ⊣ (· / R)`, `h`, the counit of `· / S`, then `hZ`. -/
theorem rdiv_le_of_le {R S : X ⟶ X} (h : R ≤ S) {W : C} {Z : W ⟶ X} (hZ : Z / R ≤ Z) : Z / S ≤ Z :=
  calc Z / S ≤ ((Z / S) ≫ R) / R := GaloisConnection.le_u_l (galois_rdiv R) (Z / S)
    _ ≤ ((Z / S) ≫ S) / R := by rel_step [] h
    _ ≤ Z / R := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv S) Z)
    _ ≤ Z := hZ

/-- **Ex 6.13**, corollary (p.147): below an inductive relation is inductive, `Inductive R` unfolded: `Z` passes the
    test for `S` (`rdiv_le_of_le`). -/
theorem inductive_of_le {R S : X ⟶ X} (hS : Inductive S) (h : R ≤ S) {W : C} (Z : W ⟶ X) (hZ : Z / R ≤ Z) : ⊤ ≤ Z :=
  calc ⊤ ≤ Z := hS Z (rdiv_le_of_le h hZ)

/-- **Ex 6.16** (p.147), the test step: for `f` simple, `Z / f°` passes the test for `W` when `Z` passes it for
    `f W f°`: `Z / f° / W = Z / (W f°)`, two units, `f° f ≤ 𝟙`, the counit of `· / (W f°)`, then `hZ`. -/
theorem rdiv_rdiv_conjugate_le {W : X ⟶ X} {f : Y ⟶ X} (hS : f° ≫ f ≤ 𝟙 X) {V : C} {Z : V ⟶ Y}
    (hZ : Z / (f ≫ W ≫ f°) ≤ Z) : Z / f° / W ≤ Z / f° :=
  calc Z / f° / W = Z / (W ≫ f°) := by rel_step [] (rdiv_comp Z W f°)
    _ ≤ ((Z / (W ≫ f°)) ≫ f°) / f° := GaloisConnection.le_u_l (galois_rdiv f°) (Z / (W ≫ f°))
    _ ≤ (((Z / (W ≫ f°)) ≫ f°) ≫ f ≫ W ≫ f°) / (f ≫ W ≫ f°) / f° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (f ≫ W ≫ f°)) ((Z / (W ≫ f°)) ≫ f°))
    _ ≤ ((Z / (W ≫ f°)) ≫ 𝟙 X ≫ W ≫ f°) / (f ≫ W ≫ f°) / f° := by rel_step [] hS
    _ = ((Z / (W ≫ f°)) ≫ W ≫ f°) / (f ≫ W ≫ f°) / f° := by rel_step [] rfl
    _ ≤ Z / (f ≫ W ≫ f°) / f° := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv (W ≫ f°)) Z)
    _ ≤ Z / f° := by rel_step [] hZ

/-- **Ex 6.16** (p.147): conjugating an inductive `W` by a map `f` (entire `𝟙 ≤ f f°`, simple `f° f ≤ 𝟙`) is inductive,
    `Inductive (f W f°)` unfolded: `⊤ ≤ ⊤ f f° ≤ ⊤ f°`, and `⊤ ≤ Z / f°` as `Z / f°` passes the test for `W`. -/
theorem inductive_conjugate {W : X ⟶ X} {f : Y ⟶ X} (hE : 𝟙 Y ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 X) (hW : Inductive W)
    {V : C} (Z : V ⟶ Y) (hZ : Z / (f ≫ W ≫ f°) ≤ Z) : ⊤ ≤ Z :=
  calc (⊤ : V ⟶ Y) = ⊤ ≫ 𝟙 Y := by rel_step [] rfl
    _ ≤ (⊤ : V ⟶ Y) ≫ f ≫ f° := by rel_step [] hE
    _ = ((⊤ : V ⟶ Y) ≫ f) ≫ f° := by rel_step [] rfl
    _ ≤ (⊤ : V ⟶ X) ≫ f° := by rel_step [] (le_top (α := V ⟶ X) (a := ⊤ ≫ f))
    _ ≤ (Z / f°) ≫ f° := by rel_step [] (hW (Z / f°) (rdiv_rdiv_conjugate_le hS hZ))
    _ ≤ Z := GaloisConnection.l_u_le (galois_rdiv f°) Z

end DivisionAllegory

/-! ### The power relator (B&dM §5.4) over memberships: Egli–Milner -/

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [DivisionAllegory C] {A B D X Y Z : C}
open Allegory

/-- `P(R) = (m R / n) ⊓ (n R° / m)°` (B&dM §5.4, Egli–Milner) for memberships `m : A ⟶ X`, `n : B ⟶ Y`: `s P(R) t`
    when each member of `t` has an `R`-preimage in `s` and each member of `s` an `R`-image in `t`. Over any
    membership, because `Obj`'s finite sets (`elems ∋`) are the same construction as `PowerAllegory.mem`'s. -/
def powerRel (m : A ⟶ X) (n : B ⟶ Y) (R : X ⟶ Y) : A ⟶ B := m ≫ R / n ⊓ (n ≫ R° / m)°

variable {m : A ⟶ X} {n : B ⟶ Y} {k : D ⟶ Z}

/-- `P(R) n ≤ m R`: a member of the target is an `R`-image of a member of the source (`∋` lax natural, B&dM p.133). -/
theorem powerRel_comp_le_comp (R : X ⟶ Y) : powerRel m n R ≫ n ≤ m ≫ R :=
  calc powerRel m n R ≫ n ≤ (m ≫ R / n) ≫ n := by rel_step [powerRel] (inf_le_left (a := m ≫ R / n) (b := (n ≫ R° / m)°))
    _ ≤ m ≫ R := GaloisConnection.l_u_le (galois_rdiv n) (m ≫ R)

/-- `m° P(R) ≤ R n°`: a member of the source has an `R`-image in the target. -/
theorem recip_comp_powerRel_le (R : X ⟶ Y) : m° ≫ powerRel m n R ≤ R ≫ n° :=
  calc m° ≫ powerRel m n R ≤ (n ≫ R°)° := recip_comp_le_recip (inf_le_right (a := m ≫ R / n) (b := (n ≫ R° / m)°))
    _ = R ≫ n° := by rel_step [] (recip_comp n R°)

/-- `W n ≤ m R ∧ m° W ≤ R n° ⟹ W ≤ P(R)` (B&dM §5.4; freyd `le_powerRel_iff`, right to left): the units of
    `(· n) ⊣ (· / n)` and `(· m) ⊣ (· / m)` on the two halves, then `h1`, `h2` under the divisions. -/
theorem le_powerRel {R : X ⟶ Y} {W : A ⟶ B} (h1 : W ≫ n ≤ m ≫ R) (h2 : m° ≫ W ≤ R ≫ n°) : W ≤ powerRel m n R :=
  calc W = W ⊓ W°° := by rel_step [] (inf_idem W)
    _ ≤ (W ≫ n) / n ⊓ ((W° ≫ m) / m)° := by
        rel_step [] (inf_le_inf (GaloisConnection.le_u_l (galois_rdiv n) W)
          (recip_mono (GaloisConnection.le_u_l (galois_rdiv m) W°)))
    _ ≤ (m ≫ R) / n ⊓ ((W° ≫ m) / m)° := by rel_step [] h1
    _ = (m ≫ R) / n ⊓ ((m° ≫ W)° / m)° := by rel_step [] rfl
    _ ≤ (m ≫ R) / n ⊓ ((R ≫ n°)° / m)° := by rel_step [] h2
    _ = powerRel m n R := by rel_step [powerRel] rfl

/-- **B&dM §5.4**: `P(R°) = P(R)°`, the converse swaps the two divisions. -/
theorem powerRel_recip (R : X ⟶ Y) : powerRel n m R° = (powerRel m n R)° :=
  calc powerRel n m R° = (m ≫ R / n)° ⊓ n ≫ R° / m := by rel_step [powerRel] (inf_comm (n ≫ R° / m) ((m ≫ R / n)°))
    _ = (powerRel m n R)° := by rel_step [powerRel] (recip_inf (m ≫ R / n) ((n ≫ R° / m)°))

/-- **B&dM §5.4**: `R ≤ S ⟹ P(R) ≤ P(S)`, each division monotone in its numerator. -/
theorem powerRel_mono {R S : X ⟶ Y} (h : R ≤ S) : powerRel m n R ≤ powerRel m n S :=
  calc powerRel m n R ≤ m ≫ S / n ⊓ (n ≫ R° / m)° := by rel_step [powerRel] h
    _ ≤ powerRel m n S := by rel_step [powerRel] (recip_mono h)

/-- `𝟙 ≤ P(𝟙)`: a set is related to itself, by the unit of `(· m) ⊣ (· / m)` on both halves. -/
theorem id_le_powerRel : 𝟙 A ≤ powerRel m m (𝟙 X) :=
  calc 𝟙 A = 𝟙 A ⊓ (𝟙 A)° := by rel_step [] (inf_idem (𝟙 A))
    _ ≤ (𝟙 A ≫ m) / m ⊓ ((𝟙 A ≫ m) / m)° := by
        rel_step [] (inf_le_inf (GaloisConnection.le_u_l (galois_rdiv m) (𝟙 A))
          (recip_mono (GaloisConnection.le_u_l (galois_rdiv m) (𝟙 A))))
    _ = powerRel m m (𝟙 X) := by rel_step [powerRel] rfl

/-- **B&dM §5.4**, the half of functoriality every membership has: `P(R) P(S) ≤ P(R S)`, by the two cancellations of
    `P(R)` and `P(S)` (freyd `powerRel_comp_le`) under the units of both divisions. -/
theorem powerRel_comp_le (R : X ⟶ Y) (S : Y ⟶ Z) : powerRel m n R ≫ powerRel n k S ≤ powerRel m k (R ≫ S) :=
  calc powerRel m n R ≫ powerRel n k S = powerRel m n R ≫ powerRel n k S ⊓ powerRel m n R ≫ powerRel n k S := by
        rel_step [] (inf_idem (powerRel m n R ≫ powerRel n k S))
    _ ≤ (powerRel m n R ≫ powerRel n k S ≫ k) / k ⊓ ((powerRel m n R ≫ powerRel n k S)° ≫ m / m)° := by
        rel_step [] (inf_le_inf (GaloisConnection.le_u_l (galois_rdiv k) (powerRel m n R ≫ powerRel n k S))
          (recip_mono (GaloisConnection.le_u_l (galois_rdiv m) (powerRel m n R ≫ powerRel n k S)°)))
    _ ≤ (powerRel m n R ≫ n ≫ S) / k ⊓ ((powerRel m n R ≫ powerRel n k S)° ≫ m / m)° := by
        rel_step [] (powerRel_comp_le_comp (m := n) (n := k) S)
    _ ≤ (m ≫ R ≫ S) / k ⊓ ((powerRel m n R ≫ powerRel n k S)° ≫ m / m)° := by
        rel_step [] (powerRel_comp_le_comp (m := m) (n := n) R)
    _ ≤ (m ≫ R ≫ S) / k ⊓ ((powerRel n k S)° ≫ n ≫ R° / m)° := by
        rel_step [] (recip_mono (recip_comp_powerRel_le (m := m) (n := n) R))
    _ ≤ (m ≫ R ≫ S) / k ⊓ (k ≫ S° ≫ R° / m)° := by
        rel_step [] (recip_mono (recip_comp_powerRel_le (m := n) (n := k) S))
    _ = powerRel m k (R ≫ S) := by rel_step [powerRel] rfl

/-- `W n ≤ m R ⟹ dom(W°) ≤ P(R° R)` (freyd `powerRel_inl_thinRel`'s `dom X° ≤ P(i° i)`, B&dM Ex 9.5): both divisions of
    `P(R° R)` hold at `dom(W°)` by `dom_recip_comp_le`, `dom(W°)` its own converse. -/
theorem dom_recip_le_powerRel {A B X' Y' : C} {W : A ⟶ B} {m : A ⟶ X'} {n : B ⟶ Y'} {R : X' ⟶ Y'}
    (h : W ≫ n ≤ m ≫ R) : dom W° ≤ powerRel n n (R° ≫ R) :=
  calc dom W° = dom W° ⊓ dom W° := by rel_step [] (inf_idem (dom W°))
    _ ≤ (dom W° ≫ n) / n ⊓ dom W° := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv n) (dom W°))
    _ ≤ (n ≫ R° ≫ R) / n ⊓ dom W° := by rel_step [] (dom_recip_comp_le h)
    _ ≤ (n ≫ R° ≫ R) / n ⊓ (((dom W°)° ≫ n) / n)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv n) (dom W°)°)
    _ = (n ≫ R° ≫ R) / n ⊓ ((dom W° ≫ n) / n)° := by
        rel_step [dom] (corefl_recip (inf_le_left (a := 𝟙 B) (b := W° ≫ W°°)))
    _ ≤ (n ≫ R° ≫ R) / n ⊓ ((n ≫ R° ≫ R) / n)° := by rel_step [] (dom_recip_comp_le h)
    _ = powerRel n n (R° ≫ R) := by rel_step [powerRel] rfl

end DivisionAllegory

/-- A tabular allegory (Freyd §2.14): every `R` is `f° g` for a jointly monic pair of maps `f`, `g`. A mixin over the
    allegory a class already carries, so a `PowerAllegory` adds it without a second `Allegory`. -/
class Tabular (C : Type u) [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [Allegory C] : Prop where
  tabulate {X Y : C} (R : X ⟶ Y) : ∃ (T : C) (f : T ⟶ X) (g : T ⟶ Y), Allegory.Tabulates f g R

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [DivisionAllegory C] [Tabular C] {A X : C}
open Allegory

/-- **B&dM §5.4**: `P(𝟙) = 𝟙`, the antisymmetry of `⊆`, over a membership `m` that tells maps apart (`f m = g m ⟹
    f = g`). `≥` is `id_le_powerRel`; `≤` tabulates `P(𝟙) = x° z`: `x m = z m` (each below the other, `x`, `z` entire,
    by the two halves of `P(𝟙)`), so `x = z` and `x° z = x° x ≤ 𝟙`. -/
theorem powerRel_id_of_ext {m : A ⟶ X} (ext : ∀ {T : C} {f g : T ⟶ A}, 𝟙 T ≤ f ≫ f° → f° ≫ f ≤ 𝟙 A →
      𝟙 T ≤ g ≫ g° → g° ≫ g ≤ 𝟙 A → f ≫ m = g ≫ m → f = g) :
    powerRel m m (𝟙 X) = 𝟙 A := by
  refine le_antisymm ?_ id_le_powerRel
  obtain ⟨T, x, z, hxE, hxS, hzE, hzS, hxz, -⟩ := Tabular.tabulate (powerRel m m (𝟙 X))
  have hzx : z ≫ m ≤ x ≫ m :=
    calc z ≫ m = 𝟙 T ≫ z ≫ m := (Category.id_comp _).symm
      _ ≤ (x ≫ x°) ≫ z ≫ m := comp_mono hxE le_rfl
      _ = x ≫ powerRel m m (𝟙 X) ≫ m := by rw [← hxz]; simp only [Category.assoc]
      _ ≤ x ≫ m ≫ 𝟙 X := comp_mono le_rfl (powerRel_comp_le_comp _)
      _ = x ≫ m := by rw [Category.comp_id]
  have hxz' : x ≫ m ≤ z ≫ m :=
    calc x ≫ m = 𝟙 T ≫ x ≫ m := (Category.id_comp _).symm
      _ ≤ (z ≫ z°) ≫ x ≫ m := comp_mono hzE le_rfl
      _ = z ≫ (m° ≫ powerRel m m (𝟙 X))° := by
        rw [← hxz]; simp only [recip_comp, recip_recip, Category.assoc]
      _ ≤ z ≫ (𝟙 X ≫ m°)° := comp_mono le_rfl (recip_mono (recip_comp_powerRel_le _))
      _ = z ≫ m := by rw [recip_comp, recip_recip, recip_id, Category.comp_id]
  calc powerRel m m (𝟙 X) = x° ≫ z := hxz.symm
    _ = x° ≫ x := by rw [ext hxE hxS hzE hzS (le_antisymm hxz' hzx)]
    _ ≤ 𝟙 A := hxS

end DivisionAllegory

namespace PowerAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, DistribLattice (X ⟶ Y)] [∀ X Y : C, OrderBot (X ⟶ Y)]
  [PowerAllegory C]
  {X Y : C}
open Allegory DivisionAllegory

/-- `⟨ΛR, ΛS⟩` is entire: `𝟙 = dom ⟨ΛR, ΛS⟩ ≤ ⟨ΛR, ΛS⟩ ⟨ΛR, ΛS⟩°`, a pair of entire arrows. -/
theorem pair_lam_entire [∀ X Y : C, OrderTop (X ⟶ Y)] {T : C} {p q : T ⟶ P Y} (h : Tabulates p q ⊤) (R S : X ⟶ Y) :
    𝟙 X ≤ pair p q (lam R) (lam S) ≫ (pair p q (lam R) (lam S))° :=
  calc 𝟙 X = dom (pair p q (lam R) (lam S)) := by
        rel_step [] (pair_entire h (inf_of_le_left (lam_entire R)) (inf_of_le_left (lam_entire S)))
    _ ≤ pair p q (lam R) (lam S) ≫ (pair p q (lam R) (lam S))° := by
        rel_step [dom] (inf_le_right (a := 𝟙 X) (b := pair p q (lam R) (lam S) ≫ (pair p q (lam R) (lam S))°))

/-- `Λ(R ⊔ S) = ⟨ΛR, ΛS⟩ cup` (B&dM p.93, (8.3.2c)) at `cup = Λ(p ∋ ⊔ q ∋)`, the union of a pair of sets:
    `R ⊔ S = ΛR ∋ ⊔ ΛS ∋ = ⟨ΛR, ΛS⟩ p ∋ ⊔ ⟨ΛR, ΛS⟩ q ∋ = ⟨ΛR, ΛS⟩ cup ∋`, and the right side is a map (entire and
    simple, `eq_lam`). -/
theorem lam_sup [∀ X Y : C, OrderTop (X ⟶ Y)] {T : C} {p q : T ⟶ P Y} (h : Tabulates p q ⊤) (R S : X ⟶ Y) :
    lam (R ⊔ S) = pair p q (lam R) (lam S) ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y) :=
  calc lam (R ⊔ S) = lam (lam R ≫ mem Y ⊔ S) := by rel_step [] (Λ_eps_eq R)
    _ = lam (lam R ≫ mem Y ⊔ lam S ≫ mem Y) := by rel_step [] (Λ_eps_eq S)
    _ = lam (dom (lam S) ≫ lam R ≫ mem Y ⊔ lam S ≫ mem Y) := by rel_step [dom] (inf_of_le_left (lam_entire S))
    _ = lam (dom (lam S) ≫ lam R ≫ mem Y ⊔ dom (lam R) ≫ lam S ≫ mem Y) := by
        rel_step [dom] (inf_of_le_left (lam_entire R))
    _ = lam ((pair p q (lam R) (lam S) ≫ p) ≫ mem Y ⊔ dom (lam R) ≫ lam S ≫ mem Y) := by
        rel_step [] (pair_outl h (lam R) (lam S))
    _ = lam ((pair p q (lam R) (lam S) ≫ p) ≫ mem Y ⊔ (pair p q (lam R) (lam S) ≫ q) ≫ mem Y) := by
        rel_step [] (pair_outr h (lam R) (lam S))
    _ = lam (pair p q (lam R) (lam S) ≫ (p ≫ mem Y ⊔ q ≫ mem Y)) := by
        rel_step [] (DistributiveAllegory.comp_sup (pair p q (lam R) (lam S)) (p ≫ mem Y) (q ≫ mem Y))
    _ = lam (pair p q (lam R) (lam S) ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y) ≫ mem Y) := by
        rel_step [] (Λ_eps_eq (p ≫ mem Y ⊔ q ≫ mem Y))
    _ = pair p q (lam R) (lam S) ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y) := by
        rel_step [] (eq_lam (entire_comp (pair_lam_entire h R S) (lam_entire (p ≫ mem Y ⊔ q ≫ mem Y)))
          (simple_comp (pair_simple h (lam_simple R) (lam_simple S)) (lam_simple (p ≫ mem Y ⊔ q ≫ mem Y))))

/-- `est(Q) = ∋ ⊓ ((Q ⊔ 𝟙) / ∋)°` (B&dM 7.1's `max`, `doc/rel-architecture.zh.typ` §1): `s est(Q) b` when `b ∈ s` and
    `b (Q ⊔ 𝟙) a` for every `a ∈ s`. -/
def est (Q : Y ⟶ Y) : P Y ⟶ Y := mem Y ⊓ ((Q ⊔ 𝟙 Y) / mem Y)°

/-- **(7.5)**: `Λ S est(Q) = S ⊓ ((Q ⊔ 𝟙) / S)°`: `Λ S` is simple, so it enters both sides of the meet, and a map
    `Λ S` divides as `(Λ S)°` (`rdiv_map`), so `((Q ⊔ 𝟙) / ∋) (Λ S)° = (Q ⊔ 𝟙) / (Λ S ∋)`. -/
theorem Λ_comp_est (S : X ⟶ Y) (Q : Y ⟶ Y) : lam S ≫ est Q = S ⊓ ((Q ⊔ 𝟙 Y) / S)° :=
  calc lam S ≫ est Q = lam S ≫ mem Y ⊓ lam S ≫ ((Q ⊔ 𝟙 Y) / mem Y)° := by
        rel_step [est] (simple_comp_inf (lam_simple S) (mem Y) ((Q ⊔ 𝟙 Y) / mem Y)°)
    _ = S ⊓ (((Q ⊔ 𝟙 Y) / mem Y) ≫ (lam S)°)° := by rel_step [] (Λ_eps_eq S)
    _ = S ⊓ ((Q ⊔ 𝟙 Y) / mem Y / lam S)° := by rel_step [] (rdiv_map (lam_entire S) (lam_simple S) ((Q ⊔ 𝟙 Y) / mem Y))
    _ = S ⊓ ((Q ⊔ 𝟙 Y) / (lam S ≫ mem Y))° := by rel_step [] (rdiv_comp (Q ⊔ 𝟙 Y) (lam S) (mem Y))
    _ = S ⊓ ((Q ⊔ 𝟙 Y) / S)° := by rel_step [] (Λ_eps_eq S)

/-- `Λ R ≤ (∋ / R)°`: `(Λ R)° R = (Λ R)° Λ R ∋ ≤ ∋`, `Λ R` simple. -/
theorem lam_le_recip_rdiv (R : X ⟶ Y) : lam R ≤ (mem Y / R)° :=
  calc lam R ≤ (((lam R)° ≫ R) / R)° := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv R) (lam R)°)
    _ = ((((lam R)° ≫ lam R) ≫ mem Y) / R)° := by rel_step [] (Λ_eps_eq R)
    _ ≤ ((𝟙 (P Y) ≫ mem Y) / R)° := recip_mono (rdiv_mono R (comp_mono (lam_simple R) (le_refl (mem Y))))
    _ = (mem Y / R)° := by rel_step [] rfl

/-- `Λ S est(Q) ≤ S`: the extremum of the image of `S` is an `S`-image. -/
theorem Λ_comp_est_le (S : X ⟶ Y) (Q : Y ⟶ Y) : lam S ≫ est Q ≤ S :=
  calc lam S ≫ est Q ≤ lam S ≫ mem Y := comp_mono le_rfl inf_le_left
    _ = S := Λ_eps_eq S

/-- `S° Λ S est(Q) ≤ Q°` for a reflexive `Q` (B&dM (7.6)'s `⟹` half; freyd `recip_comp_Λ_comp_est_le`): (7.5), the
    converse of the counit `((Q ⊔ 𝟙) / S) S ≤ Q ⊔ 𝟙`, then `Q ⊔ 𝟙 ≤ Q`. -/
theorem recip_comp_Λ_comp_est_le {Q : Y ⟶ Y} (hQ : 𝟙 Y ≤ Q) (S : X ⟶ Y) : S° ≫ lam S ≫ est Q ≤ Q° :=
  calc S° ≫ lam S ≫ est Q = S° ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / S)°) := by rel_step [] (Λ_comp_est S Q)
    _ ≤ (Q ⊔ 𝟙 Y)° := by rel_step [] (recip_comp_le_recip (inf_le_right (a := S) (b := ((Q ⊔ 𝟙 Y) / S)°)))
    _ ≤ Q° := by rel_step [] (sup_le (le_refl Q) hQ)

/-- `est(Q) ≤ ∋` (B&dM 7.1): a greatest element is a member. -/
theorem est_le_mem (Q : Y ⟶ Y) : est Q ≤ mem Y :=
  calc est Q
    _ ≤ mem Y := by rel_step [est] (inf_le_left (a := mem Y) (b := ((Q ⊔ 𝟙 Y) / mem Y)°))

/-- `∋° est(Q) ≤ (Q ⊔ 𝟙)°` (B&dM 7.1): a greatest element is `Q ⊔ 𝟙`-above every member, the counit of `· ∋ ⊣ · / ∋`. -/
theorem recip_mem_comp_est_le (Q : Y ⟶ Y) : (mem Y)° ≫ est Q ≤ (Q ⊔ 𝟙 Y)° :=
  calc (mem Y)° ≫ est Q
    _ ≤ (Q ⊔ 𝟙 Y)° := by
        rel_step [est] (recip_comp_le_recip (inf_le_right (a := mem Y) (b := ((Q ⊔ 𝟙 Y) / mem Y)°)))

/-- `∋° P(R) est(Q) ≤ R Q°` for a reflexive `Q` (B&dM p.221, the head of (9.3); freyd `powerRel_comp_est_le_div` before the
    division): a member of the source has an `R`-image in the target, which `est(Q)` keeps below `Q°`. -/
theorem recip_mem_comp_powerRel_comp_est_le {Q : Y ⟶ Y} (hQ : 𝟙 Y ≤ Q) (R : X ⟶ Y) :
    (mem X)° ≫ powerRel (mem X) (mem Y) R ≫ est Q ≤ R ≫ Q° :=
  calc (mem X)° ≫ powerRel (mem X) (mem Y) R ≫ est Q ≤ R ≫ (mem Y)° ≫ est Q := by
        rel_step [] (recip_comp_powerRel_le (m := mem X) (n := mem Y) R)
    _ ≤ R ≫ (Q ⊔ 𝟙 Y)° := by rel_step [] (recip_mem_comp_est_le Q)
    _ ≤ R ≫ Q° := by rel_step [] (sup_le (le_refl Q) hQ)

/-- The universal property of `est` (B&dM (7.6), freyd `le_Λ_comp_est_iff`), its `⟸` half: `W ≤ S` and
    `S° W ≤ (Q ⊔ 𝟙)°` give `W ≤ Λ S est(Q)`, the unit of the division under converse, then (7.5). The `⟹` half is
    `Λ_comp_est_le` and the counit `((Q ⊔ 𝟙) / S) S ≤ Q ⊔ 𝟙`. -/
theorem le_Λ_comp_est {S : X ⟶ Y} {Q : Y ⟶ Y} {W : X ⟶ Y} (h1 : W ≤ S) (h2 : S° ≫ W ≤ (Q ⊔ 𝟙 Y)°) :
    W ≤ lam S ≫ est Q :=
  calc W = W ⊓ W := by rel_step [] (inf_idem W)
    _ ≤ S ⊓ W := by rel_step [] h1
    _ ≤ S ⊓ ((W° ≫ S) / S)° := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv S) W°)
    _ ≤ S ⊓ ((Q ⊔ 𝟙 Y) / S)° := by rel_step [] h2
    _ = lam S ≫ est Q := by rel_step [] (Λ_comp_est S Q)

/-- Absorption (B&dM (4.21)): `f Λ(R) = Λ(f R)` for a map `f`, by the universal property at `f Λ(R)`, a map as maps compose. -/
theorem comp_Λ_of_map {W : C} {f : W ⟶ X} (hE : 𝟙 W ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 X) (R : X ⟶ Y) :
    f ≫ lam R = lam (f ≫ R) :=
  calc f ≫ lam R = lam ((f ≫ lam R) ≫ mem Y) := eq_lam (entire_comp hE (lam_entire R)) (simple_comp hS (lam_simple R))
    _ = lam (f ≫ R) := by rel_step [] (Λ_eps_eq R)
/-! #### The transpose read back in a second membership `m : Q ⟶ Y`: `Λ R (Λ m)°`
`Q` is another representation of sets (`Obj`'s sorted arrays, `m = elems ∋`): `Λ R (Λ m)°` sends a point to the `Q`
holding its image set, simple always, entire where `Q` holds that set. -/

/-- `(Λ R)° R ≤ ∋` (B&dM 4.6's bound on `Λ`, freyd `comp_Λ_recip_le_recip_eps`): the converse of `R° Λ R ≤ ∋°`, the
    counit of `(· R) ⊣ (· / R)` below `Λ R ≤ (∋ / R)°`. -/
theorem recip_lam_comp_le (R : X ⟶ Y) : (lam R)° ≫ R ≤ mem Y :=
  calc (lam R)° ≫ R = (R° ≫ lam R)° := by rel_step [] rfl
    _ ≤ (mem Y)°° := recip_mono (recip_comp_le_recip (lam_le_recip_rdiv R))
    _ = mem Y := by rel_step [] rfl

/-- `∋° (Λ R)° = R°`: the converse of `Λ R ∋ = R` (B&dM 4.6), the form a calc rewrites inside `∋° (Λ R)° W`. -/
theorem recip_mem_comp_recip_lam (R : X ⟶ Y) : (mem Y)° ≫ (lam R)° = R° :=
  calc (mem Y)° ≫ (lam R)° = (lam R ≫ mem Y)° := by rel_step [] rfl
    _ = R° := by rel_step [] (Λ_eps_eq R)

/-- `(Λ R (Λ m)°) m ≤ R`: `(Λ m)° Λ m ≤ 𝟙` (`Λ m` simple), then `Λ R ∋ = R`. -/
theorem lam_comp_recip_lam_comp_le {Q : C} (R : X ⟶ Y) (m : Q ⟶ Y) : (lam R ≫ (lam m)°) ≫ m ≤ R :=
  calc (lam R ≫ (lam m)°) ≫ m = lam R ≫ ((lam m)° ≫ lam m) ≫ mem Y := by rel_step [] (Λ_eps_eq m)
    _ ≤ lam R ≫ 𝟙 (P Y) ≫ mem Y := comp_mono (le_refl (lam R)) (comp_mono (lam_simple m) (le_refl (mem Y)))
    _ = R := by rel_step [] (Λ_eps_eq R)

/-- `(Λ R (Λ m)°)° R ≤ m`: `(Λ R)° R ≤ ∋` (`recip_lam_comp_le`), then `Λ m ∋ = m`. -/
theorem recip_lam_comp_recip_lam_comp_le {Q : C} (R : X ⟶ Y) (m : Q ⟶ Y) : (lam R ≫ (lam m)°)° ≫ R ≤ m :=
  calc (lam R ≫ (lam m)°)° ≫ R = lam m ≫ (lam R)° ≫ R := by rel_step [] rfl
    _ ≤ lam m ≫ mem Y := comp_mono (le_refl (lam m)) (recip_lam_comp_le R)
    _ = m := Λ_eps_eq m

/-- `R ≤ (Λ R (Λ m)°) m` where `Λ R (Λ m)°` is entire: `R ≤ (Λ R (Λ m)°)(Λ R (Λ m)°)° R`, and `(Λ R)° R ≤ ∋`. -/
theorem le_lam_comp_recip_lam_comp {Q : C} {R : X ⟶ Y} {m : Q ⟶ Y}
    (h : 𝟙 X ≤ (lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)°) : R ≤ (lam R ≫ (lam m)°) ≫ m :=
  calc R = 𝟙 X ≫ R := by rel_step [] rfl
    _ ≤ ((lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)°) ≫ R := comp_mono h (le_refl R)
    _ = (lam R ≫ (lam m)°) ≫ lam m ≫ (lam R)° ≫ R := by rel_step [] rfl
    _ ≤ (lam R ≫ (lam m)°) ≫ lam m ≫ mem Y :=
        comp_mono (le_refl (lam R ≫ (lam m)°)) (comp_mono (le_refl (lam m)) (recip_lam_comp_le R))
    _ = (lam R ≫ (lam m)°) ≫ m := by rel_step [] (Λ_eps_eq m)

/-- `Λ R (Λ m)° ≤ R / m ⊓ (m / R)°` (B&dM 4.6's bound on `Λ`, read in `m`): `(Λ R (Λ m)°) m ≤ Λ R ∋ = R` as `(Λ m)° Λ m ≤ 𝟙`, and
    `(Λ R (Λ m)°)° R = Λ m (Λ R)° R ≤ Λ m ∋ = m` (`comp_Λ_recip_le_recip_eps`). -/
theorem lam_comp_recip_lam_le {Q : C} (R : X ⟶ Y) (m : Q ⟶ Y) :
    lam R ≫ (lam m)° ≤ R / m ⊓ (m / R)° :=
  calc lam R ≫ (lam m)° = lam R ≫ (lam m)° ⊓ lam R ≫ (lam m)° := by rel_step [] (inf_idem (lam R ≫ (lam m)°))
    _ ≤ ((lam R ≫ (lam m)°) ≫ m) / m ⊓ lam R ≫ (lam m)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv m) (lam R ≫ (lam m)°))
    _ ≤ ((lam R ≫ (lam m)°) ≫ m) / m ⊓ (((lam R ≫ (lam m)°)° ≫ R) / R)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv R) (lam R ≫ (lam m)°)°)
    _ ≤ R / m ⊓ (((lam R ≫ (lam m)°)° ≫ R) / R)° := by rel_step [] (lam_comp_recip_lam_comp_le R m)
    _ ≤ R / m ⊓ (m / R)° := by rel_step [] (recip_lam_comp_recip_lam_comp_le R m)

/-- `(Λ R (Λ m)°) m = R` where `Λ R (Λ m)°` is entire (freyd `Λ_comp_eps`): `≤` by `lam_comp_recip_lam_le`; `≥` as
    `R ≤ (Λ R (Λ m)°)(Λ R (Λ m)°)° R` and `(Λ R)° R ≤ ∋` (`comp_Λ_recip_le_recip_eps`). -/
theorem lam_comp_recip_lam_comp_eq {Q : C} {R : X ⟶ Y} {m : Q ⟶ Y}
    (h : 𝟙 X ≤ (lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)°) : (lam R ≫ (lam m)°) ≫ m = R :=
  calc (lam R ≫ (lam m)°) ≫ m = (lam R ≫ (lam m)°) ≫ m ⊓ R := by
        rel_step [] (inf_of_le_left (lam_comp_recip_lam_comp_le R m))
    _ = R := by rel_step [] (inf_of_le_right (le_lam_comp_recip_lam_comp h))

/-- `Λ R (Λ m)°` is entire for a simple `R` when `Q` holds every set of at most one member, the coreflexive
    `𝟙 ⊓ (∋° \ 𝟙) / ∋`: `𝟙 ≤ Λ R (𝟙 ⊓ (Λ R)° Λ R) (Λ R)°` (modular law), and `(Λ R)° Λ R` passes both divisions,
    `∋° (Λ R)° Λ R ∋ = R° R ≤ 𝟙`. -/
theorem id_le_lam_comp_recip_lam {Q : C} {R : X ⟶ Y} (hR : R° ≫ R ≤ 𝟙 Y) {m : Q ⟶ Y}
    (hm : 𝟙 (P Y) ⊓ (mem Y)° \ 𝟙 Y / mem Y ≤ (lam m)° ≫ lam m) :
    𝟙 X ≤ (lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)° :=
  calc 𝟙 X ≤ lam R ≫ (lam R)° := by rel_step [] (lam_entire R)
    _ = (lam R ≫ 𝟙 (P Y) ⊓ lam R) ≫ (lam R)° := by rel_step [] (inf_idem (lam R))
    _ ≤ (lam R ≫ (𝟙 (P Y) ⊓ (lam R)° ≫ lam R)) ≫ (lam R)° := by rel_step [] (modular' (lam R) (𝟙 (P Y)) (lam R))
    _ ≤ (lam R ≫ (𝟙 (P Y) ⊓ (((lam R)° ≫ lam R) ≫ mem Y) / mem Y)) ≫ (lam R)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem Y)) ((lam R)° ≫ lam R))
    _ ≤ (lam R ≫ (𝟙 (P Y) ⊓ ((mem Y)° \ ((mem Y)° ≫ (lam R)° ≫ lam R ≫ mem Y)) / mem Y)) ≫ (lam R)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_ldiv (mem Y)°) ((lam R)° ≫ lam R ≫ mem Y))
    _ = (lam R ≫ (𝟙 (P Y) ⊓ ((mem Y)° \ ((mem Y)° ≫ (lam R)° ≫ R)) / mem Y)) ≫ (lam R)° := by rel_step [] (Λ_eps_eq R)
    _ = (lam R ≫ (𝟙 (P Y) ⊓ ((mem Y)° \ (R° ≫ R)) / mem Y)) ≫ (lam R)° := by rel_step [] (recip_mem_comp_recip_lam R)
    _ ≤ (lam R ≫ (𝟙 (P Y) ⊓ (mem Y)° \ 𝟙 Y / mem Y)) ≫ (lam R)° := by rel_step [] hR
    _ ≤ (lam R ≫ ((lam m)° ≫ lam m)) ≫ (lam R)° := by rel_step [] hm
    _ = (lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)° := by rel_step [] rfl

/-- `τ = Λ 𝟙`, the singleton map (freyd `singletonMap`). -/
abbrev singletonMap (Y : C) : Y ⟶ P Y := lam (𝟙 Y)

/-- `τ ≤ ∋°`: `τ° = τ° τ ∋ ≤ ∋`, `τ` being simple. -/
theorem singletonMap_le_recip_mem : singletonMap Y ≤ (mem Y)° :=
  calc singletonMap Y ≤ (mem Y / 𝟙 Y)° := lam_le_recip_rdiv (𝟙 Y)
    _ ≤ ((mem Y / 𝟙 Y) ≫ 𝟙 Y)° := by rel_step [] rfl
    _ ≤ (mem Y)° := recip_mono (GaloisConnection.l_u_le (galois_rdiv (𝟙 Y)) (mem Y))

/-- **thin-up** (§8.1.1, p.80), its `⟸` half (the one its users cite): `W ∋ ≤ S` and `S° W ≤ Q° ∋°` give
    `W ≤ Λ S thin(Q)`. `W ≤ Λ S (Λ S)° W` (`Λ S` entire), and `(Λ S)° W` passes both halves of `thin`: the unit of
    `/ ∋` with `(Λ S)° S ≤ ∋`, the unit of `∋° \\` with `∋° (Λ S)° = S°`. The `⟹` half is `thin_comp_le`,
    `recip_comp_thin_le` after `Λ S ∋ = S`, `S° Λ S ≤ ∋°`. -/
theorem le_lam_comp_thin {S : X ⟶ Y} {Q : Y ⟶ Y} {W : X ⟶ P Y} (h1 : W ≫ mem Y ≤ S)
    (h2 : S° ≫ W ≤ Q° ≫ (mem Y)°) : W ≤ lam S ≫ thin (mem Y) Q :=
  calc W = 𝟙 X ≫ W := by rel_step [] rfl
    _ ≤ (lam S ≫ (lam S)°) ≫ W := by rel_step [] (lam_entire S)
    _ = lam S ≫ ((lam S)° ≫ W ⊓ (lam S)° ≫ W) := by rel_step [] (inf_idem ((lam S)° ≫ W))
    _ ≤ lam S ≫ ((((lam S)° ≫ W) ≫ mem Y) / mem Y ⊓ (lam S)° ≫ W) := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem Y)) ((lam S)° ≫ W))
    _ ≤ lam S ≫ (((lam S)° ≫ S) / mem Y ⊓ (lam S)° ≫ W) := by rel_step [] h1
    _ ≤ lam S ≫ (mem Y / mem Y ⊓ (lam S)° ≫ W) := by rel_step [] (recip_lam_comp_le S)
    _ ≤ lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((mem Y)° ≫ (lam S)° ≫ W)) := by
        rel_step [] (GaloisConnection.le_u_l (galois_ldiv (mem Y)°) ((lam S)° ≫ W))
    _ = lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ (S° ≫ W)) := by rel_step [] (Λ_eps_eq S)
    _ ≤ lam S ≫ thin (mem Y) Q := by rel_step [thin] h2

/-- **thin-intro-up1** (8.1.2a) (§8.1.2, p.81): `𝟙 ≤ Q` gives `est(R) ≤ thin(Q) est(R)`, as `𝟙 ≤ thin(Q)`. -/
theorem est_le_thin_comp_est {Q : Y ⟶ Y} (R : Y ⟶ Y) (hQ : 𝟙 Y ≤ Q) : est R ≤ thin (mem Y) Q ≫ est R :=
  calc est R = 𝟙 (P Y) ≫ est R := by rel_step [] rfl
    _ ≤ thin (mem Y) Q ≫ est R := by rel_step [] (id_le_thin (mem Y) hQ)

/-- **thin-intro-up2** (8.1.2b, 8.1.2c) (§8.1.2, p.81): `Q ≤ R`, `R R ≤ R` give `thin(Q) est(R) ≤ est(R)`, both halves
    of `est`: `thin(Q) est(R) ≤ thin(Q) ∋ ≤ ∋` (8.1.2b), and `(thin(Q) est(R))° ∋ ≤ est(R)° ∋ Q ≤ (R ⊔ 𝟙) Q ≤ R ⊔ 𝟙`
    (8.1.2c). -/
theorem thin_comp_est_le_est {Q R : Y ⟶ Y} (hQR : Q ≤ R) (hR : R ≫ R ≤ R) : thin (mem Y) Q ≫ est R ≤ est R :=
  calc thin (mem Y) Q ≫ est R = thin (mem Y) Q ≫ est R ⊓ thin (mem Y) Q ≫ est R := by
        rel_step [] (inf_idem (thin (mem Y) Q ≫ est R))
    _ ≤ thin (mem Y) Q ≫ mem Y ⊓ thin (mem Y) Q ≫ est R := by
        rel_step [est] (inf_le_left (a := mem Y) (b := ((R ⊔ 𝟙 Y) / mem Y)°))
    _ ≤ mem Y ⊓ thin (mem Y) Q ≫ est R := by rel_step [] (thin_comp_le (mem Y) Q)
    _ ≤ mem Y ⊓ (((thin (mem Y) Q ≫ est R)° ≫ mem Y) / mem Y)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem Y)) (thin (mem Y) Q ≫ est R)°)
    _ ≤ mem Y ⊓ (((est R)° ≫ mem Y ≫ Q) / mem Y)° := by rel_step [] (recip_comp_thin_le (mem Y) Q)
    _ ≤ mem Y ⊓ ((((R ⊔ 𝟙 Y) / mem Y) ≫ mem Y ≫ Q) / mem Y)° := by
        rel_step [est] (inf_le_right (a := mem Y) (b := ((R ⊔ 𝟙 Y) / mem Y)°))
    _ ≤ mem Y ⊓ (((R ⊔ 𝟙 Y) ≫ Q) / mem Y)° := by rel_step [] (GaloisConnection.l_u_le (galois_rdiv (mem Y)) (R ⊔ 𝟙 Y))
    _ = mem Y ⊓ ((R ≫ Q ⊔ Q) / mem Y)° := by rel_step [] (DistributiveAllegory.sup_comp R (𝟙 Y) Q)
    _ ≤ mem Y ⊓ ((R ≫ R ⊔ R) / mem Y)° := by rel_step [] hQR
    _ ≤ mem Y ⊓ ((R ⊔ R) / mem Y)° := by rel_step [] hR
    _ = mem Y ⊓ (R / mem Y)° := by rel_step [] (sup_idem R)
    _ ≤ est R := by rel_step [est] (le_sup_left (a := R) (b := 𝟙 Y))

/-- **thin-intro** (§8.1.2, p.81): `𝟙 ≤ Q ≤ R`, `R R ≤ R` give `est(R) = thin(Q) est(R)`: thin-intro-up1 and
    thin-intro-up2 as the two sides of a meet. -/
theorem est_eq_thin_comp_est {Q R : Y ⟶ Y} (hQ : 𝟙 Y ≤ Q) (hQR : Q ≤ R) (hR : R ≫ R ≤ R) :
    est R = thin (mem Y) Q ≫ est R :=
  calc est R = est R ⊓ thin (mem Y) Q ≫ est R := by rel_step [] (inf_of_le_left (est_le_thin_comp_est R hQ))
    _ = thin (mem Y) Q ≫ est R := by rel_step [] (inf_of_le_right (thin_comp_est_le_est hQR hR))

/-- **thin-82** (8.2) (§8.1.3, p.82): `est(Q) τ ≤ thin(Q)` for reflexive `Q`: keeping one extremum is a thinning, since
    `est(Q) τ ∋ = est(Q) ≤ ∋` and `∋° est(Q) τ ≤ Q° τ ≤ Q° ∋°`. -/
theorem est_comp_singletonMap_le_thin {Q : Y ⟶ Y} (hQ : 𝟙 Y ≤ Q) : est Q ≫ singletonMap Y ≤ thin (mem Y) Q :=
  calc est Q ≫ singletonMap Y = est Q ≫ singletonMap Y ⊓ est Q ≫ singletonMap Y := by
        rel_step [] (inf_idem (est Q ≫ singletonMap Y))
    _ ≤ ((est Q ≫ singletonMap Y) ≫ mem Y) / mem Y ⊓ (mem Y)° \ ((mem Y)° ≫ est Q ≫ singletonMap Y) :=
        inf_le_inf (GaloisConnection.le_u_l (galois_rdiv (mem Y)) (est Q ≫ singletonMap Y))
          (GaloisConnection.le_u_l (galois_ldiv (mem Y)°) (est Q ≫ singletonMap Y))
    _ = est Q / mem Y ⊓ (mem Y)° \ ((mem Y)° ≫ est Q ≫ singletonMap Y) := by rel_step [singletonMap] (Λ_eps_eq (𝟙 Y))
    _ ≤ mem Y / mem Y ⊓ (mem Y)° \ ((mem Y)° ≫ est Q ≫ singletonMap Y) := by
        rel_step [est] (inf_le_left (a := mem Y) (b := ((Q ⊔ 𝟙 Y) / mem Y)°))
    _ ≤ mem Y / mem Y ⊓ (mem Y)° \ ((Q ⊔ 𝟙 Y)° ≫ singletonMap Y) := by
        rel_step [est] (recip_comp_le_recip (inf_le_right (a := mem Y) (b := ((Q ⊔ 𝟙 Y) / mem Y)°)))
    _ ≤ mem Y / mem Y ⊓ (mem Y)° \ (Q° ≫ singletonMap Y) := by rel_step [] (sup_le (le_refl Q) hQ)
    _ ≤ thin (mem Y) Q := by rel_step [thin] (singletonMap_le_recip_mem (Y := Y))

/-- **thin-83** (8.3) (§8.1.3, p.83): `S° S ⊓ (R ⊔ 𝟙) ≤ Q` gives `Λ S est(R) τ ≤ Λ S thin(Q)`. thin-up's chain at
    `X = Λ S est(R) τ`: its `∋`-condition `Λ S est(R) τ ∋ = Λ S est(R) ≤ S`, and its `∋°`-condition `S° Λ S est(R) =
    S° (S ⊓ ((R ⊔ 𝟙) / S)°) ≤ S° S ⊓ (R ⊔ 𝟙)°` (7.5), then `h` and `τ ≤ ∋°`. -/
theorem lam_comp_est_comp_singletonMap_le_thin (S : X ⟶ Y) {Q R : Y ⟶ Y} (h : S° ≫ S ⊓ (R ⊔ 𝟙 Y) ≤ Q) :
    lam S ≫ est R ≫ singletonMap Y ≤ lam S ≫ thin (mem Y) Q :=
  calc lam S ≫ est R ≫ singletonMap Y = 𝟙 X ≫ lam S ≫ est R ≫ singletonMap Y := by rel_step [] rfl
    _ ≤ (lam S ≫ (lam S)°) ≫ lam S ≫ est R ≫ singletonMap Y := by rel_step [] (lam_entire S)
    _ = lam S ≫ ((lam S)° ≫ lam S ≫ est R ≫ singletonMap Y ⊓ (lam S)° ≫ lam S ≫ est R ≫ singletonMap Y) := by rel_step [] (inf_idem ((lam S)° ≫ lam S ≫ est R ≫ singletonMap Y))
    _ ≤ lam S ≫ ((((lam S)° ≫ lam S ≫ est R ≫ singletonMap Y) ≫ mem Y) / mem Y ⊓ (lam S)° ≫ lam S ≫ est R ≫ singletonMap Y) := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem Y)) ((lam S)° ≫ lam S ≫ est R ≫ singletonMap Y))
    _ = lam S ≫ (((lam S)° ≫ lam S ≫ est R) / mem Y ⊓ (lam S)° ≫ lam S ≫ est R ≫ singletonMap Y) := by rel_step [singletonMap] (Λ_eps_eq (𝟙 Y))
    _ ≤ lam S ≫ (((lam S)° ≫ S) / mem Y ⊓ (lam S)° ≫ lam S ≫ est R ≫ singletonMap Y) := by rel_step [] (Λ_comp_est_le S R)
    _ ≤ lam S ≫ (mem Y / mem Y ⊓ (lam S)° ≫ lam S ≫ est R ≫ singletonMap Y) := by rel_step [] (recip_lam_comp_le S)
    _ ≤ lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((mem Y)° ≫ (lam S)° ≫ lam S ≫ est R ≫ singletonMap Y)) := by
        rel_step [] (GaloisConnection.le_u_l (galois_ldiv (mem Y)°) ((lam S)° ≫ lam S ≫ est R ≫ singletonMap Y))
    _ = lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ (S° ≫ lam S ≫ est R ≫ singletonMap Y)) := by rel_step [] (Λ_eps_eq S)
    _ = lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ (S° ≫ (S ⊓ ((R ⊔ 𝟙 Y) / S)°) ≫ singletonMap Y)) := by rel_step [] (Λ_comp_est S R)
    _ ≤ lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((S° ≫ S ⊓ S° ≫ ((R ⊔ 𝟙 Y) / S)°) ≫ singletonMap Y)) := by
        rel_step [] (comp_inf_le S° S ((R ⊔ 𝟙 Y) / S)°)
    _ ≤ lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((S° ≫ S ⊓ (R ⊔ 𝟙 Y)°) ≫ singletonMap Y)) := by
        rel_step [] (recip_comp_le_recip (le_refl ((R ⊔ 𝟙 Y) / S)°))
    _ = lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((S° ≫ S ⊓ (R ⊔ 𝟙 Y))° ≫ singletonMap Y)) := by
        rel_step [] (recip_inf (S° ≫ S) (R ⊔ 𝟙 Y))
    _ ≤ lam S ≫ (mem Y / mem Y ⊓ (mem Y)° \ (Q° ≫ singletonMap Y)) := by rel_step [] h
    _ ≤ lam S ≫ thin (mem Y) Q := by rel_step [thin] (singletonMap_le_recip_mem (Y := Y))

/-- The existential image `E(S) = Λ(∋ S) : P X → P Y` (B&dM §5.1): the set of the `S`-images of the members. -/
def existsImage (S : X ⟶ Y) : P X ⟶ P Y := lam (mem X ≫ S)

/-- `Λ(R) E(S) = Λ(R S)`: absorption of the map `Λ R`, then `Λ(R) ∋ = R`. -/
theorem lam_comp_existsImage {W : C} (R : W ⟶ X) (S : X ⟶ Y) : lam R ≫ existsImage S = lam (R ≫ S) :=
  calc lam R ≫ existsImage S = lam (lam R ≫ mem X ≫ S) := by
        rel_step [existsImage] (comp_Λ_of_map (lam_entire R) (lam_simple R) (mem X ≫ S))
    _ = lam (R ≫ S) := by rel_step [] (Λ_eps_eq R)

/-- **thin-84** (8.4) (§8.1.3, companion PDF p.85): `P(thin(Q)) union ≤ union thin(Q)` with `union = E(∋) = Λ(∋ ∋)`:
    thinning each member set, then the union, is a thinning of the union. thin-up's chain at `S = ∋ ∋`: its
    `∋`-condition by `union ∋ = ∋ ∋`, `P(R) ∋ ≤ ∋ R`, `thin(Q) ∋ ≤ ∋`; its `∋°`-condition by `∋° P(R) ≤ R ∋°`,
    `∋° thin(Q) ≤ Q° ∋°`, and `(∋ ∋)° union ≤ ∋°`. -/
theorem powerRel_thin_comp_existsImage_le (Q : Y ⟶ Y) : powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y) ≤ existsImage (mem Y) ≫ thin (mem Y) Q :=
  calc powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y) = 𝟙 (P (P Y)) ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y) := by rel_step [] rfl
    _ ≤ (existsImage (mem Y) ≫ (existsImage (mem Y))°) ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y) := by rel_step [existsImage] (lam_entire (mem (P Y) ≫ mem Y))
    _ = existsImage (mem Y) ≫ ((existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y) ⊓ (existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) := by rel_step [] (inf_idem ((existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)))
    _ ≤ existsImage (mem Y) ≫ ((((existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) ≫ mem Y) / mem Y ⊓ (existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem Y)) ((existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)))
    _ = existsImage (mem Y) ≫ (((existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ mem (P Y) ≫ mem Y) / mem Y ⊓ (existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) := by
        rel_step [existsImage] (Λ_eps_eq (mem (P Y) ≫ mem Y))
    _ ≤ existsImage (mem Y) ≫ (((existsImage (mem Y))° ≫ (mem (P Y) ≫ thin (mem Y) Q) ≫ mem Y) / mem Y ⊓ (existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) := by
        rel_step [] (powerRel_comp_le_comp (m := mem (P Y)) (n := mem (P Y)) (thin (mem Y) Q))
    _ ≤ existsImage (mem Y) ≫ (((existsImage (mem Y))° ≫ mem (P Y) ≫ mem Y) / mem Y ⊓ (existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) := by rel_step [] (thin_comp_le (mem Y) Q)
    _ ≤ existsImage (mem Y) ≫ (mem Y / mem Y ⊓ (existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) := by rel_step [existsImage] (recip_lam_comp_le (mem (P Y) ≫ mem Y))
    _ ≤ existsImage (mem Y) ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((mem Y)° ≫ (existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y))) := by
        rel_step [] (GaloisConnection.le_u_l (galois_ldiv (mem Y)°) ((existsImage (mem Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)))
    _ = existsImage (mem Y) ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((mem (P Y) ≫ mem Y)° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y))) := by
        rel_step [existsImage] (recip_mem_comp_recip_lam (mem (P Y) ≫ mem Y))
    _ ≤ existsImage (mem Y) ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((mem Y)° ≫ (thin (mem Y) Q ≫ (mem (P Y))°) ≫ existsImage (mem Y))) := by
        rel_step [] (recip_comp_powerRel_le (m := mem (P Y)) (n := mem (P Y)) (thin (mem Y) Q))
    _ ≤ existsImage (mem Y) ≫ (mem Y / mem Y ⊓ (mem Y)° \ ((Q° ≫ (mem Y)°) ≫ (mem (P Y))° ≫ existsImage (mem Y))) := by
        rel_step [] (recip_comp_thin_le (mem Y) Q)
    _ ≤ existsImage (mem Y) ≫ thin (mem Y) Q := by rel_step [thin, existsImage] (recip_lam_comp_le (mem (P Y) ≫ mem Y))

/-- The `S` branch loses under `U` (B&dM Ex 7.41; companion p.63): `U ≤ U R R° U` (`R` entire), then the modular
    split `(U R)° (S ⊓ T°) ≤ R° S ⊓ (T U R)°` meets strictness `S° R ⊓ (Q ⊔ 𝟙) = ⊥` when `T U R ≤ Q ⊔ 𝟙`. -/
theorem corefl_comp_inf_recip_le_bot {R S : X ⟶ Y} {U : X ⟶ X} {Q : Y ⟶ Y} {T : Y ⟶ X} (hU1 : U ≤ 𝟙 X)
    (hRe : 𝟙 X ≤ R ≫ R°) (hs : (S° ≫ R) ⊓ (Q ⊔ 𝟙 Y) = ⊥) (hT : T ≫ U ≫ R ≤ (Q ⊔ 𝟙 Y)) : U ≫ (S ⊓ T°) ≤ ⊥ :=
  calc U ≫ (S ⊓ T°) = U ≫ U ≫ (S ⊓ T°) := by rel_step [] (corefl_comp_self hU1)
    _ ≤ U ≫ R ≫ R° ≫ U ≫ (S ⊓ T°) := by
        rel_step [] (comp_mono (comp_mono (le_refl U) hRe) (le_refl (U ≫ (S ⊓ T°))))
    _ ≤ U ≫ R ≫ (R° ≫ U ≫ S ⊓ R° ≫ U ≫ T°) := by rel_step [] (comp_inf_le (R° ≫ U) S T°)
    _ ≤ U ≫ R ≫ (R° ≫ S ⊓ R° ≫ U ≫ T°) := by rel_step [] (corefl_comp_le hU1 S)
    _ = U ≫ R ≫ (R° ≫ S ⊓ R° ≫ U° ≫ T°) := by rel_step [] (corefl_recip hU1)
    _ ≤ U ≫ R ≫ (R° ≫ S ⊓ (Q ⊔ 𝟙 Y)°) := by rel_step [] (recip_mono hT)
    _ = U ≫ R ≫ (S° ≫ R ⊓ (Q ⊔ 𝟙 Y))° := by rel_step [] (recip_inf (S° ≫ R) (Q ⊔ 𝟙 Y))
    _ = U ≫ R ≫ (⊥ : Y ⟶ Y)° := by rel_step [] hs
    _ = U ≫ R ≫ (⊥ : Y ⟶ Y) := by rel_step [] (DistributiveAllegory.recip_bot (X := Y) (Y := Y))
    _ = U ≫ (⊥ : X ⟶ Y) := by rel_step [] (DistributiveAllegory.comp_bot (Z := Y) R)
    _ = ⊥ := by rel_step [] (DistributiveAllegory.comp_bot (Z := Y) U)

/-- The `≤` half of `lam_sup_comp_est` (B&dM Ex 7.41, 7.39): (7.5) gives `W ⊓ T°`, `W = U R ⊔ S`, `T = (Q ⊔ 𝟙) / W`;
    split by `U ⊔ V = 𝟙`; under `U` the `S` branch loses (`corefl_comp_inf_recip_le_bot`), under `V` the `R` branch
    vanishes (`U ⊓ V = ⊥`). -/
theorem lam_sup_comp_est_le {R S : X ⟶ Y} {U V : X ⟶ X} (Q : Y ⟶ Y) (hs : (S° ≫ R) ⊓ (Q ⊔ 𝟙 Y) = ⊥)
    (hRe : 𝟙 X ≤ R ≫ R°) (hUV : U ⊔ V = 𝟙 X) (hUV' : U ⊓ V = ⊥) (hU1 : U ≤ 𝟙 X) (hV1 : V ≤ 𝟙 X) :
    lam (U ≫ R ⊔ S) ≫ est Q ≤ U ≫ R ⊔ V ≫ S :=
  calc lam (U ≫ R ⊔ S) ≫ est Q = (U ≫ R ⊔ S) ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° := by rel_step [] (Λ_comp_est (U ≫ R ⊔ S) Q)
    _ = (U ⊔ V) ≫ ((U ≫ R ⊔ S) ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) := by rel_step [] hUV
    _ = U ≫ ((U ≫ R ⊔ S) ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) ⊔ V ≫ ((U ≫ R ⊔ S) ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) := by rel_step [] (DistributiveAllegory.sup_comp U V ((U ≫ R ⊔ S) ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°))
    _ = U ≫ (((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ (U ≫ R ⊔ S)) ⊔ V ≫ (((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ (U ≫ R ⊔ S)) := by rel_step [] (inf_comm (U ≫ R ⊔ S) ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°)
    _ = U ≫ (((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ U ≫ R ⊔ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ S) ⊔ V ≫ (((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ U ≫ R ⊔ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ S) := by
        rel_step [] (inf_sup_left ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° (U ≫ R) S)
    _ = U ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊔ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ S) ⊔ V ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊔ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊓ S) := by rel_step [] (inf_comm ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° (U ≫ R))
    _ = U ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊔ S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) ⊔ V ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊔ S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) := by rel_step [] (inf_comm ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° S)
    _ = (U ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) ⊔ U ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°)) ⊔ V ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))° ⊔ S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) := by
        rel_step [] (DistributiveAllegory.comp_sup U (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°))
    _ = (U ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) ⊔ U ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°)) ⊔ (V ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) ⊔ V ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°)) := by
        rel_step [] (DistributiveAllegory.comp_sup V (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°) (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S))°))
    _ = (U ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R) ⊓ (Q ⊔ 𝟙 Y) / S)°) ⊔ U ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R) ⊓ (Q ⊔ 𝟙 Y) / S)°)) ⊔ (V ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R) ⊓ (Q ⊔ 𝟙 Y) / S)°) ⊔ V ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R) ⊓ (Q ⊔ 𝟙 Y) / S)°)) := by
        rel_step [] (rdiv_sup (Q ⊔ 𝟙 Y) (U ≫ R) S)
    _ ≤ (U ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°) ⊔ U ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°)) ⊔ (V ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°) ⊔ V ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°)) := by
        rel_step [] (inf_le_left (a := (Q ⊔ 𝟙 Y) / (U ≫ R)) (b := (Q ⊔ 𝟙 Y) / S))
    _ ≤ (U ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°) ⊔ ⊥) ⊔ (V ≫ (U ≫ R ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°) ⊔ V ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°)) := by
        rel_step [] (corefl_comp_inf_recip_le_bot hU1 hRe hs (GaloisConnection.l_u_le (galois_rdiv (U ≫ R)) (Q ⊔ 𝟙 Y)))
    _ ≤ (U ≫ U ≫ R ⊔ ⊥) ⊔ (V ≫ U ≫ R ⊔ V ≫ (S ⊓ ((Q ⊔ 𝟙 Y) / (U ≫ R))°)) := by rel_step [] (inf_le_left (a := U ≫ R) (b := ((Q ⊔ 𝟙 Y) / (U ≫ R))°))
    _ ≤ (U ≫ U ≫ R ⊔ ⊥) ⊔ (V ≫ U ≫ R ⊔ V ≫ S) := by rel_step [] (inf_le_left (a := S) (b := ((Q ⊔ 𝟙 Y) / (U ≫ R))°))
    _ = (U ≫ R ⊔ ⊥) ⊔ (V ≫ U ≫ R ⊔ V ≫ S) := by rel_step [] (corefl_comp_self hU1)
    _ ≤ (U ≫ R ⊔ ⊥) ⊔ ((V ⊓ U) ≫ R ⊔ V ≫ S) := by rel_step [] (corefl_comp_corefl_le_inf hV1 hU1)
    _ = (U ≫ R ⊔ ⊥) ⊔ ((U ⊓ V) ≫ R ⊔ V ≫ S) := by rel_step [] (inf_comm V U)
    _ = (U ≫ R ⊔ ⊥) ⊔ ((⊥ : X ⟶ X) ≫ R ⊔ V ≫ S) := by rel_step [] hUV'
    _ = (U ≫ R ⊔ ⊥) ⊔ (⊥ ⊔ V ≫ S) := by rel_step [] (DistributiveAllegory.bot_comp (X := X) R)
    _ = U ≫ R ⊔ (⊥ ⊔ V ≫ S) := by rel_step [] (sup_bot_eq (U ≫ R))
    _ = U ≫ R ⊔ V ≫ S := by rel_step [] (bot_sup_eq (V ≫ S))

/-- The `≥` premise of `lam_sup_comp_est` (B&dM Ex 7.41, 7.39): `(U R ⊔ S)° (U R ⊔ V S) ≤ (Q ⊔ 𝟙)°` branch by branch:
    `R`, `S` simple, `U V = ⊥`, and the beat premise `S° R ≤ (Q ⊔ 𝟙)°`. -/
theorem recip_sup_comp_sup_le {R S : X ⟶ Y} {U V : X ⟶ X} (Q : Y ⟶ Y) (hR : R° ≫ R ≤ 𝟙 Y) (hS : S° ≫ S ≤ 𝟙 Y)
    (hb : S° ≫ R ≤ (Q ⊔ 𝟙 Y)°) (hUV' : U ⊓ V = ⊥) (hU1 : U ≤ 𝟙 X) (hV1 : V ≤ 𝟙 X) :
    (U ≫ R ⊔ S)° ≫ (U ≫ R ⊔ V ≫ S) ≤ (Q ⊔ 𝟙 Y)° :=
  calc (U ≫ R ⊔ S)° ≫ (U ≫ R ⊔ V ≫ S) = (R° ≫ U° ⊔ S°) ≫ (U ≫ R ⊔ V ≫ S) := by
        rel_step [] (DistributiveAllegory.recip_sup (U ≫ R) S)
    _ = (R° ≫ U ⊔ S°) ≫ (U ≫ R ⊔ V ≫ S) := by rel_step [] (corefl_recip hU1)
    _ = R° ≫ U ≫ (U ≫ R ⊔ V ≫ S) ⊔ S° ≫ (U ≫ R ⊔ V ≫ S) := by rel_step [] (DistributiveAllegory.sup_comp (R° ≫ U) S° (U ≫ R ⊔ V ≫ S))
    _ = (R° ≫ U ≫ U ≫ R ⊔ R° ≫ U ≫ V ≫ S) ⊔ S° ≫ (U ≫ R ⊔ V ≫ S) := by
        rel_step [] (DistributiveAllegory.comp_sup (R° ≫ U) (U ≫ R) (V ≫ S))
    _ = (R° ≫ U ≫ U ≫ R ⊔ R° ≫ U ≫ V ≫ S) ⊔ (S° ≫ U ≫ R ⊔ S° ≫ V ≫ S) := by
        rel_step [] (DistributiveAllegory.comp_sup S° (U ≫ R) (V ≫ S))
    _ = (R° ≫ U ≫ R ⊔ R° ≫ U ≫ V ≫ S) ⊔ (S° ≫ U ≫ R ⊔ S° ≫ V ≫ S) := by rel_step [] (corefl_comp_self hU1)
    _ ≤ (R° ≫ U ≫ R ⊔ R° ≫ (U ⊓ V) ≫ S) ⊔ (S° ≫ U ≫ R ⊔ S° ≫ V ≫ S) := by
        rel_step [] (corefl_comp_corefl_le_inf hU1 hV1)
    _ = (R° ≫ U ≫ R ⊔ R° ≫ (⊥ : X ⟶ X) ≫ S) ⊔ (S° ≫ U ≫ R ⊔ S° ≫ V ≫ S) := by rel_step [] hUV'
    _ = (R° ≫ U ≫ R ⊔ R° ≫ (⊥ : X ⟶ Y)) ⊔ (S° ≫ U ≫ R ⊔ S° ≫ V ≫ S) := by
        rel_step [] (DistributiveAllegory.bot_comp (X := X) S)
    _ = (R° ≫ U ≫ R ⊔ ⊥) ⊔ (S° ≫ U ≫ R ⊔ S° ≫ V ≫ S) := by rel_step [] (DistributiveAllegory.comp_bot (Z := Y) R°)
    _ = R° ≫ U ≫ R ⊔ (S° ≫ U ≫ R ⊔ S° ≫ V ≫ S) := by rel_step [] (sup_bot_eq (R° ≫ U ≫ R))
    _ ≤ R° ≫ R ⊔ (S° ≫ R ⊔ S° ≫ V ≫ S) := by rel_step [] (corefl_comp_le hU1 R)
    _ ≤ R° ≫ R ⊔ (S° ≫ R ⊔ S° ≫ S) := by rel_step [] (corefl_comp_le hV1 S)
    _ ≤ 𝟙 Y ⊔ (S° ≫ R ⊔ S° ≫ S) := by rel_step [] hR
    _ ≤ 𝟙 Y ⊔ (S° ≫ R ⊔ 𝟙 Y) := by rel_step [] hS
    _ ≤ (Q ⊔ 𝟙 Y)° ⊔ (S° ≫ R ⊔ (Q ⊔ 𝟙 Y)°) := by rel_step [] (DistributiveAllegory.id_le_recip_sup_id Q)
    _ ≤ (Q ⊔ 𝟙 Y)° ⊔ ((Q ⊔ 𝟙 Y)° ⊔ (Q ⊔ 𝟙 Y)°) := by rel_step [] hb
    _ = (Q ⊔ 𝟙 Y)° ⊔ (Q ⊔ 𝟙 Y)° := by rel_step [] (sup_idem (Q ⊔ 𝟙 Y)°)
    _ = (Q ⊔ 𝟙 Y)° := by rel_step [] (sup_idem (Q ⊔ 𝟙 Y)°)

/-- **filter-step**, **takewhile-step** (B&dM Ex 7.41, 7.39; companion p.63, p.56): the extremum of a two-branch join over
    a coreflexive partition `U ⊔ V = 𝟙`, `U ⊓ V = ⊥`, `R` a map: `Λ(U R ⊔ S) est(Q) = U R ⊔ V S`, where the `R` branch
    beats the `S` one (`S° R ≤ (Q ⊔ 𝟙)°`) strictly (`S° R ⊓ (Q ⊔ 𝟙) = ⊥`). (7.5), then each side by the partition. -/
theorem lam_sup_comp_est {R S : X ⟶ Y} {U V : X ⟶ X} (Q : Y ⟶ Y) (hR : R° ≫ R ≤ 𝟙 Y) (hS : S° ≫ S ≤ 𝟙 Y)
    (hb : S° ≫ R ≤ (Q ⊔ 𝟙 Y)°) (hs : (S° ≫ R) ⊓ (Q ⊔ 𝟙 Y) = ⊥) (hRe : 𝟙 X ≤ R ≫ R°) (hUV : U ⊔ V = 𝟙 X)
    (hUV' : U ⊓ V = ⊥) : lam (U ≫ R ⊔ S) ≫ est Q = U ≫ R ⊔ V ≫ S :=
  calc lam (U ≫ R ⊔ S) ≫ est Q = lam (U ≫ R ⊔ S) ≫ est Q ⊓ (U ≫ R ⊔ V ≫ S) := by
        rel_step [] (inf_of_le_left (lam_sup_comp_est_le Q hs hRe hUV hUV' (le_trans le_sup_left (le_of_eq hUV))
          (le_trans le_sup_right (le_of_eq hUV))))
    _ = U ≫ R ⊔ V ≫ S := by
        rel_step [] (inf_of_le_right (le_Λ_comp_est (sup_le le_sup_left (le_trans (corefl_comp_le (le_trans le_sup_right (le_of_eq hUV)) S) le_sup_right)) (recip_sup_comp_sup_le Q hR hS hb hUV' (le_trans le_sup_left (le_of_eq hUV)) (le_trans le_sup_right (le_of_eq hUV)))))

variable {Z : C}

/-- A leg of `P(R S) ≤ P(R) P(S)` (freyd `powerRel_leg_bound`): for `x` simple, `z` a map and `∋° x° z ≤ R S'° ∋°`, the
    leg `x° Λ W`, `W = x ∋ R ⊓ z ∋ S'`, is below `P(R)`, by its two divisions. Its `∋`-half: `x° Λ W ∋ = x° W ≤
    x° x ∋ R ≤ ∋ R`, `x` simple. Its `∋°`-half: `(Λ W)° x ∋ ≤ (Λ W)° (x ∋ ⊓ z z° x ∋) ≤ (Λ W)° (x ∋ ⊓ z ∋ S' R°)`,
    the modular law gives `(Λ W)° W R° = (Λ W)° Λ W ∋ R° ≤ ∋ R°`, `Λ W` simple. -/
theorem recip_comp_lam_le_powerRel {T : C} {x : T ⟶ P X} {z : T ⟶ P Z} (hxS : x° ≫ x ≤ 𝟙 (P X))
    (hzE : 𝟙 T ≤ z ≫ z°) (R : X ⟶ Y) (S' : Z ⟶ Y)
    (h : (mem X)° ≫ x° ≫ z ≤ R ≫ S'° ≫ (mem Z)°) :
    x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') ≤ powerRel (mem X) (mem Y) R :=
  calc x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') = x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') ⊓ x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') := by
        rel_step [] (inf_idem (x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S')))
    _ ≤ ((x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S')) ≫ mem Y) / mem Y ⊓ x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem Y)) (x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S')))
    _ = (x° ≫ (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S')) / mem Y ⊓ x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') := by
        rel_step [] (Λ_eps_eq (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))
    _ ≤ (x° ≫ x ≫ mem X ≫ R) / mem Y ⊓ x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') := by
        rel_step [] (inf_le_left (a := x ≫ mem X ≫ R) (b := z ≫ mem Z ≫ S'))
    _ ≤ (mem X ≫ R) / mem Y ⊓ x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') := by rel_step [] hxS
    _ ≤ (mem X ≫ R) / mem Y ⊓ (((x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ mem X) / mem X)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem X)) (x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))°)
    _ = (mem X ≫ R) / mem Y ⊓ (((lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ (x ≫ mem X ⊓ x ≫ mem X)) / mem X)° := by
        rel_step [] (inf_idem (x ≫ mem X))
    _ ≤ (mem X ≫ R) / mem Y ⊓ (((lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ (x ≫ mem X ⊓ z ≫ z° ≫ x ≫ mem X)) / mem X)° := by
        rel_step [] hzE
    _ ≤ (mem X ≫ R) / mem Y ⊓ (((lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ (x ≫ mem X ⊓ z ≫ mem Z ≫ S' ≫ R°)) / mem X)° := by
        rel_step [] h
    _ = (mem X ≫ R) / mem Y ⊓ (((lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ (z ≫ mem Z ≫ S' ≫ R° ⊓ x ≫ mem X)) / mem X)° := by
        rel_step [] (inf_comm (x ≫ mem X) (z ≫ mem Z ≫ S' ≫ R°))
    _ ≤ (mem X ≫ R) / mem Y ⊓ (((lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ ((z ≫ mem Z ≫ S' ⊓ x ≫ mem X ≫ R) ≫ R°)) / mem X)° := by rel_step [] (modular (z ≫ mem Z ≫ S') R° (x ≫ mem X))
    _ = (mem X ≫ R) / mem Y ⊓ (((lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ ((x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') ≫ R°)) / mem X)° := by rel_step [] (inf_comm (z ≫ mem Z ≫ S') (x ≫ mem X ≫ R))
    _ = (mem X ≫ R) / mem Y ⊓ (((lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') ≫ mem Y ≫ R°) / mem X)° := by rel_step [] (Λ_eps_eq (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))
    _ ≤ (mem X ≫ R) / mem Y ⊓ ((mem Y ≫ R°) / mem X)° := by rel_step [] (lam_simple (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S'))
    _ = powerRel (mem X) (mem Y) R := by rel_step [powerRel] rfl

/-- `∋° E(f) ≤ f ∋°` for an entire `f`: `∋° E(f) ≤ f f° ∋° Λ(∋ f) = f (∋ f)° Λ(∋ f) ≤ f ∋°`. -/
theorem recip_mem_comp_existsImage_le {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) : (mem X)° ≫ existsImage f ≤ f ≫ (mem Y)° :=
  calc (mem X)° ≫ existsImage f = 𝟙 X ≫ (mem X)° ≫ existsImage f := by rel_step [] rfl
    _ ≤ (f ≫ f°) ≫ (mem X)° ≫ existsImage f := by rel_step [] hE
    _ ≤ f ≫ (mem Y)° := by rel_step [existsImage] (recip_lam_comp_le (mem X ≫ f))

/-- `E(f) ≤ P(f)` for an entire `f`, by the two divisions of `P(f)`: `E(f) ∋ = ∋ f` and `∋° E(f) ≤ f ∋°`. -/
theorem existsImage_le_powerRel {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) : existsImage f ≤ powerRel (mem X) (mem Y) f :=
  calc existsImage f = existsImage f ⊓ existsImage f := by rel_step [] (inf_idem (existsImage f))
    _ ≤ ((existsImage f ≫ mem Y) / mem Y) ⊓ existsImage f := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem Y)) (existsImage f))
    _ = ((mem X ≫ f) / mem Y) ⊓ existsImage f := by rel_step [existsImage] (Λ_eps_eq (mem X ≫ f))
    _ ≤ (mem X ≫ f) / mem Y ⊓ (((existsImage f)° ≫ mem X) / mem X)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem X)) (existsImage f)°)
    _ ≤ (mem X ≫ f) / mem Y ⊓ ((mem Y ≫ f°) / mem X)° := by rel_step [] (recip_mem_comp_existsImage_le hE)
    _ = powerRel (mem X) (mem Y) f := by rel_step [powerRel] rfl

/-- Whiskered `Λ R ∋ = R`: `D R ≤ D R'` gives `D Λ(R) ∋ ≤ D Λ(R') ∋`. -/
theorem comp_lam_comp_mem_le {W : C} {D : W ⟶ W} {R R' : W ⟶ X} (h : D ≫ R ≤ D ≫ R') :
    (D ≫ lam R) ≫ mem X ≤ (D ≫ lam R') ≫ mem X :=
  calc (D ≫ lam R) ≫ mem X = D ≫ R := by rel_step [] (Λ_eps_eq R)
    _ ≤ D ≫ R' := by rel_step [] h
    _ = (D ≫ lam R') ≫ mem X := by rel_step [] (Λ_eps_eq R')

/-- `D Λ(U)` is simple for a coreflexive `D`: `(Λ U)° D° D Λ U = (Λ U)° D Λ U ≤ (Λ U)° Λ U ≤ 𝟙`. -/
theorem corefl_comp_lam_simple {W : C} {D : W ⟶ W} (hD : D ≤ 𝟙 W) (U : W ⟶ X) :
    (D ≫ lam U)° ≫ D ≫ lam U ≤ 𝟙 (P X) :=
  calc (D ≫ lam U)° ≫ D ≫ lam U = (lam U)° ≫ (D° ≫ D) ≫ lam U := by rel_step [] rfl
    _ = (lam U)° ≫ (D ≫ D) ≫ lam U := by rel_step [] (corefl_recip hD)
    _ = (lam U)° ≫ D ≫ lam U := by rel_step [] (corefl_comp_self_assoc hD (lam U))
    _ ≤ (lam U)° ≫ 𝟙 W ≫ lam U := by rel_step [] hD
    _ ≤ 𝟙 (P X) := by rel_step [] (lam_simple U)

/-- The body of a dynamic program lies in its relational core (B&dM Prop 9.1, companion `dp-disjoint`, p.222):
    `Λ(W) thin(Q) P(K) est(R) ≤ W K`, as `est(R) ≤ ∋`, `P(K) ∋ ≤ ∋ K`, `thin(Q) ∋ ≤ ∋` and `Λ(W) ∋ = W`. -/
theorem lam_comp_thin_comp_powerRel_comp_est_le {S B : C} (W : X ⟶ S) (Q : S ⟶ S) (K : S ⟶ B) (R : B ⟶ B) :
    lam W ≫ thin (mem S) Q ≫ powerRel (mem S) (mem B) K ≫ est R ≤ W ≫ K :=
  calc lam W ≫ thin (mem S) Q ≫ powerRel (mem S) (mem B) K ≫ est R
      ≤ lam W ≫ thin (mem S) Q ≫ powerRel (mem S) (mem B) K ≫ mem B := by
        rel_step [est] (inf_le_left (a := mem B) (b := ((R ⊔ 𝟙 B) / mem B)°))
    _ ≤ lam W ≫ thin (mem S) Q ≫ mem S ≫ K := by rel_step [] (powerRel_comp_le_comp (m := mem S) (n := mem B) K)
    _ ≤ lam W ≫ mem S ≫ K := by rel_step [] (thin_comp_le (mem S) Q)
    _ = W ≫ K := by rel_step [] (Λ_eps_eq W)

/-- `thin(Q) E(f) ∋ ≤ ∋ f` (freyd `powerRel_inl_thinRel`, B&dM Ex 9.5): `E(f) ∋ = ∋ f`, then thinning shrinks. -/
theorem thin_comp_existsImage_comp_mem_le (f : X ⟶ Y) (Q : X ⟶ X) :
    (thin (mem X) Q ≫ existsImage f) ≫ mem Y ≤ mem X ≫ f :=
  calc (thin (mem X) Q ≫ existsImage f) ≫ mem Y = thin (mem X) Q ≫ mem X ≫ f := by
        rel_step [existsImage] (Λ_eps_eq (mem X ≫ f))
    _ ≤ mem X ≫ f := by rel_step [] (thin_comp_le (mem X) Q)

/-- `E(f) thin(Q) ∋ ≤ ∋ f` (freyd `powerRel_inl_thinRel`, B&dM Ex 9.5): thinning shrinks, then `E(f) ∋ = ∋ f`. -/
theorem existsImage_comp_thin_comp_mem_le (f : X ⟶ Y) (Q : Y ⟶ Y) :
    (existsImage f ≫ thin (mem Y) Q) ≫ mem Y ≤ mem X ≫ f :=
  calc (existsImage f ≫ thin (mem Y) Q) ≫ mem Y ≤ existsImage f ≫ mem Y := by rel_step [] (thin_comp_le (mem Y) Q)
    _ = mem X ≫ f := by rel_step [existsImage] (Λ_eps_eq (mem X ≫ f))

open DistributiveAllegory in
/-- The `∋°` half of `thin(Q₁) P(i) ≤ P(i) thin(Q₁ + Q₂)` (freyd `powerRel_inl_thinRel`, B&dM Ex 9.5):
    `i° ∋° thin(Q₁) E(i) ≤ i° Q₁° ∋° E(i) ≤ i° Q₁° i ∋° ≤ (Q₁ + Q₂)° ∋°`. -/
theorem recip_comp_thin_comp_existsImage_le {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X)
    (Q₂ : Y ⟶ Y) : (mem X ≫ i)° ≫ thin (mem X) Q₁ ≫ existsImage i ≤ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ (mem S)° :=
  calc (mem X ≫ i)° ≫ thin (mem X) Q₁ ≫ existsImage i ≤ i° ≫ Q₁° ≫ (mem X)° ≫ existsImage i := by
        rel_step [] (recip_comp_thin_le (mem X) Q₁)
    _ ≤ i° ≫ Q₁° ≫ i ≫ (mem S)° := by rel_step [] (recip_mem_comp_existsImage_le (ge_of_eq (IsCoproduct.inl_recip h)))
    _ ≤ (i° ≫ Q₁° ≫ i ⊔ j° ≫ Q₂° ≫ j) ≫ (mem S)° := by
        rel_step [] (le_sup_left (a := i° ≫ Q₁° ≫ i) (b := j° ≫ Q₂° ≫ j))
    _ = (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ (mem S)° := by rel_step [] (junc_recip (i := i) (j := j) (Q₁ ≫ i) (Q₂ ≫ j))

open DistributiveAllegory in
/-- `E(i) thin(Q₁ + Q₂) P(i°) ≤ thin(Q₁)` (freyd `powerRel_inl_thinRel`'s `X P(i°) ≤ thin(Q₁)`, B&dM Ex 9.5), by the two
    divisions of `thin(Q₁)`: `… ∋ ≤ E(i) ∋ i° = ∋ i i° = ∋` and `∋° … ≤ i (Q₁ + Q₂)° i° ∋° = Q₁° ∋°`. -/
theorem existsImage_comp_thin_comp_powerRel_le {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X)
    (Q₂ : Y ⟶ Y) : existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° ≤ thin (mem X) Q₁ :=
  calc existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i°
      = existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° ⊓
          existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° := by
        rel_step [] (inf_idem (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i°))
    _ ≤ ((existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i°) ≫ mem X) / mem X ⊓
          existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem X))
          (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i°))
    _ ≤ (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ mem S ≫ i°) / mem X ⊓
          existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° := by
        rel_step [] (powerRel_comp_le_comp (m := mem S) (n := mem X) i°)
    _ ≤ (existsImage i ≫ mem S ≫ i°) / mem X ⊓
          existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° := by
        rel_step [] (thin_comp_le (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))
    _ = (mem X ≫ i ≫ i°) / mem X ⊓ existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° := by
        rel_step [existsImage] (Λ_eps_eq (mem X ≫ i))
    _ = mem X / mem X ⊓ existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° := by
        rel_step [] (IsCoproduct.inl_recip h)
    _ ≤ mem X / mem X ⊓ (mem X)° \ ((mem X)° ≫ existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i°) := by
        rel_step [] (GaloisConnection.le_u_l (galois_ldiv (mem X)°)
          (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i°))
    _ ≤ mem X / mem X ⊓ (mem X)° \ (i ≫ (mem S)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i°) := by
        rel_step [] (recip_mem_comp_existsImage_le (ge_of_eq (IsCoproduct.inl_recip h)))
    _ ≤ mem X / mem X ⊓ (mem X)° \ (i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ (mem S)° ≫ powerRel (mem S) (mem X) i°) := by
        rel_step [] (recip_comp_thin_le (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))
    _ ≤ mem X / mem X ⊓ (mem X)° \ (i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ i° ≫ (mem X)°) := by
        rel_step [] (recip_comp_powerRel_le (m := mem S) (n := mem X) i°)
    _ = mem X / mem X ⊓ (mem X)° \ (Q₁° ≫ (mem X)°) := by
        rel_step [] (IsCoproduct.inl_comp_junc_recip_comp_inl_recip h Q₁ Q₂)
    _ = thin (mem X) Q₁ := by rel_step [thin] rfl

/-- Maps into `P Y` are told apart by `∋` (B&dM 4.6, reflection): `f = Λ(f ∋) = Λ(g ∋) = g`. -/
theorem eq_of_comp_mem_eq {T : C} {f g : T ⟶ P Y} (hfE : 𝟙 T ≤ f ≫ f°) (hfS : f° ≫ f ≤ 𝟙 (P Y))
    (hgE : 𝟙 T ≤ g ≫ g°) (hgS : g° ≫ g ≤ 𝟙 (P Y)) (h : f ≫ mem Y = g ≫ mem Y) : f = g :=
  calc f = lam (f ≫ mem Y) := by rel_step [] (eq_lam hfE hfS)
    _ = lam (g ≫ mem Y) := by rel_step [] h
    _ = g := by rel_step [] (eq_lam hgE hgS)

section Tabular
variable [Tabular C]

/-- The `x` leg of `powerRel_comp` (B&dM §5.4): `∋° x° z = ∋° P(R S) ≤ R S ∋°` at a tabulation `x° z` of `P(R S)`. -/
theorem recip_comp_tab_le {T : C} {x : T ⟶ P X} {z : T ⟶ P Z} (R : X ⟶ Y) (S : Y ⟶ Z) (hxz : x° ≫ z = powerRel (mem X) (mem Z) (R ≫ S)) :
    (mem X)° ≫ x° ≫ z ≤ R ≫ S°° ≫ (mem Z)° :=
  calc (mem X)° ≫ x° ≫ z = (mem X)° ≫ powerRel (mem X) (mem Z) (R ≫ S) := by rel_step [] hxz
    _ ≤ (R ≫ S) ≫ (mem Z)° := by rel_step [] (recip_comp_powerRel_le (m := mem X) (n := mem Z) (R ≫ S))
    _ = R ≫ S°° ≫ (mem Z)° := by rel_step [] (recip_recip S)

/-- The `z` leg of `powerRel_comp` (B&dM §5.4): `∋° z° x = (x° z ∋)° = (P(R S) ∋)° ≤ (∋ R S)°`. -/
theorem recip_comp_tab_recip_le {T : C} {x : T ⟶ P X} {z : T ⟶ P Z} (R : X ⟶ Y) (S : Y ⟶ Z)
    (hxz : x° ≫ z = powerRel (mem X) (mem Z) (R ≫ S)) : (mem Z)° ≫ z° ≫ x ≤ S° ≫ R° ≫ (mem X)° :=
  calc (mem Z)° ≫ z° ≫ x = ((x° ≫ z) ≫ mem Z)° := by rel_step [] rfl
    _ = (powerRel (mem X) (mem Z) (R ≫ S) ≫ mem Z)° := by rel_step [] hxz
    _ ≤ (mem X ≫ R ≫ S)° := by rel_step [] (powerRel_comp_le_comp (m := mem X) (n := mem Z) (R ≫ S))
    _ = S° ≫ R° ≫ (mem X)° := by rel_step [] rfl

/-- **B&dM §5.4**, the `≥` half of `powerRel_comp` at a tabulation `P(R S) = x° z` (freyd `powerRel_comp`): factor it
    through `h = Λ(x ∋ R ⊓ z ∋ S°)`: `x° z ≤ x° h h° z`, `x° h ≤ P(R)` and `z° h ≤ P(S°) = P(S)°`. -/
theorem powerRel_comp_ge {T : C} {x : T ⟶ P X} {z : T ⟶ P Z} (hxE : 𝟙 T ≤ x ≫ x°) (hxS : x° ≫ x ≤ 𝟙 (P X))
    (hzE : 𝟙 T ≤ z ≫ z°) (hzS : z° ≫ z ≤ 𝟙 (P Z)) (R : X ⟶ Y) (S : Y ⟶ Z) (hxz : x° ≫ z = powerRel (mem X) (mem Z) (R ≫ S)) :
    powerRel (mem X) (mem Z) (R ≫ S) ≤ powerRel (mem X) (mem Y) R ≫ powerRel (mem Y) (mem Z) S :=
  calc powerRel (mem X) (mem Z) (R ≫ S) = x° ≫ 𝟙 T ≫ z := by rel_step [] hxz
    _ ≤ x° ≫ (lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°) ≫ (lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°))°) ≫ z := by rel_step [] (lam_entire (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°))
    _ = (x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°)) ≫ (z° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°))° := by rel_step [] rfl
    _ ≤ powerRel (mem X) (mem Y) R ≫ (z° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°))° := by
        rel_step [] (recip_comp_lam_le_powerRel hxS hzE R S° (recip_comp_tab_le R S hxz))
    _ = powerRel (mem X) (mem Y) R ≫ (z° ≫ lam (z ≫ mem Z ≫ S° ⊓ x ≫ mem X ≫ R))° := by rel_step [] (inf_comm (x ≫ mem X ≫ R) (z ≫ mem Z ≫ S°))
    _ ≤ powerRel (mem X) (mem Y) R ≫ (powerRel (mem Z) (mem Y) S°)° := by
        rel_step [] (recip_comp_lam_le_powerRel hzS hxE S° R (recip_comp_tab_recip_le R S hxz))
    _ = powerRel (mem X) (mem Y) R ≫ powerRel (mem Y) (mem Z) S := by rel_step [] (powerRel_recip (m := mem Y) (n := mem Z) S)

/-- **B&dM §5.4**: `P(𝟙) = 𝟙` at `∋`, whose maps `Λ` tells apart: `f = Λ(f ∋) = Λ(g ∋) = g` (`lam_up`). -/
theorem powerRel_id : powerRel (mem X) (mem X) (𝟙 X) = 𝟙 (P X) :=
  powerRel_id_of_ext eq_of_comp_mem_eq

/-- **B&dM §5.4**: `P(R) P(S) = P(R S)`. `≤` is `powerRel_comp_le`; `≥` tabulates `P(R S) = x° z` and factors it through
    `h = Λ(x ∋ R ⊓ z ∋ S°)`: `x° z ≤ x° h h° z`, `x° h ≤ P(R)` and `z° h ≤ P(S°) = P(S)°`, the two legs (freyd
    `powerRel_comp`). -/
theorem powerRel_comp (R : X ⟶ Y) (S : Y ⟶ Z) :
    powerRel (mem X) (mem Y) R ≫ powerRel (mem Y) (mem Z) S = powerRel (mem X) (mem Z) (R ≫ S) := by
  obtain ⟨T, x, z, hxE, hxS, hzE, hzS, hxz, -⟩ := Tabular.tabulate (powerRel (mem X) (mem Z) (R ≫ S))
  exact le_antisymm (powerRel_comp_le R S) (powerRel_comp_ge hxE hxS hzE hzS R S hxz)

/-- `P(f) ≤ E(f)` for a map `f`: `P(f) ≤ E(f) E(f)° P(f) ≤ E(f) P(f)° P(f) = E(f) P(f° f) ≤ E(f) P(𝟙) = E(f)`. -/
theorem powerRel_le_existsImage {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Y) :
    powerRel (mem X) (mem Y) f ≤ existsImage f :=
  calc powerRel (mem X) (mem Y) f = 𝟙 (P X) ≫ powerRel (mem X) (mem Y) f := by rel_step [] rfl
    _ ≤ (existsImage f ≫ (existsImage f)°) ≫ powerRel (mem X) (mem Y) f := by
        rel_step [existsImage] (lam_entire (mem X ≫ f))
    _ ≤ (existsImage f ≫ (powerRel (mem X) (mem Y) f)°) ≫ powerRel (mem X) (mem Y) f := by
        rel_step [] (existsImage_le_powerRel hE)
    _ = existsImage f ≫ powerRel (mem Y) (mem X) f° ≫ powerRel (mem X) (mem Y) f := by
        rel_step [] (powerRel_recip (m := mem X) (n := mem Y) f)
    _ = existsImage f ≫ powerRel (mem Y) (mem Y) (f° ≫ f) := by rel_step [] (powerRel_comp f° f)
    _ ≤ existsImage f ≫ powerRel (mem Y) (mem Y) (𝟙 Y) := by rel_step [powerRel] hS
    _ = existsImage f := by rel_step [] (powerRel_id (X := Y))

/-- **B&dM §5.4**: `P(f) = E(f)` for a map `f`: `P(f) ≤ E(f)` and `E(f) ≤ P(f)` as the two sides of a meet. -/
theorem powerRel_eq_existsImage {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Y) :
    powerRel (mem X) (mem Y) f = existsImage f :=
  calc powerRel (mem X) (mem Y) f = powerRel (mem X) (mem Y) f ⊓ existsImage f := by
        rel_step [] (inf_of_le_left (powerRel_le_existsImage hE hS))
    _ = existsImage f := by rel_step [] (inf_of_le_right (existsImage_le_powerRel hE))

/-- **B&dM §5.4**: `Λ(R f) = Λ(R) P(f)` for a map `f` (`Λ(R inl) = Λ(R) P(inl)` at a coproduct): `P(f) = E(f)`,
    then absorption. -/
theorem lam_comp_map {W : C} {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Y) (R : W ⟶ X) :
    lam (R ≫ f) = lam R ≫ powerRel (mem X) (mem Y) f :=
  calc lam (R ≫ f) = lam R ≫ existsImage f := by rel_step [] (lam_comp_existsImage R f)
    _ = lam R ≫ powerRel (mem X) (mem Y) f := by rel_step [] (powerRel_eq_existsImage hE hS)

/-- Two simple arrows with the same members agree: `z ∋ ≤ x ∋`, `x ∋ ≤ z ∋ ⟹ x° z ≤ 𝟙`, as `x° z ≤ P(𝟙) = 𝟙` by its two divisions:
    `x° z ∋ ≤ x° x ∋ ≤ ∋` and `(x° z)° ∋ = z° x ∋ ≤ z° z ∋ ≤ ∋`. -/
theorem recip_comp_le_id_of_mem {W : C} {x z : W ⟶ P X} (hx : x° ≫ x ≤ 𝟙 (P X)) (hz : z° ≫ z ≤ 𝟙 (P X))
    (h1 : z ≫ mem X ≤ x ≫ mem X) (h2 : x ≫ mem X ≤ z ≫ mem X) : x° ≫ z ≤ 𝟙 (P X) :=
  calc x° ≫ z = x° ≫ z ⊓ x° ≫ z := by rel_step [] (inf_idem (x° ≫ z))
    _ ≤ ((x° ≫ z) ≫ mem X) / mem X ⊓ x° ≫ z := by rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem X)) (x° ≫ z))
    _ ≤ ((x° ≫ x) ≫ mem X) / mem X ⊓ x° ≫ z := by rel_step [] h1
    _ ≤ (𝟙 (P X) ≫ mem X) / mem X ⊓ x° ≫ z := by rel_step [] hx
    _ ≤ (𝟙 (P X) ≫ mem X) / mem X ⊓ (((x° ≫ z)° ≫ mem X) / mem X)° := by
        rel_step [] (GaloisConnection.le_u_l (galois_rdiv (mem X)) (x° ≫ z)°)
    _ ≤ (𝟙 (P X) ≫ mem X) / mem X ⊓ (((z° ≫ z) ≫ mem X) / mem X)° := by rel_step [] h2
    _ ≤ (𝟙 (P X) ≫ mem X) / mem X ⊓ ((𝟙 (P X) ≫ mem X) / mem X)° := by rel_step [] hz
    _ = powerRel (mem X) (mem X) (𝟙 X) := by rel_step [powerRel] rfl
    _ = 𝟙 (P X) := by rel_step [] (powerRel_id (X := X))

/-- One half of `corefl_comp_lam`: `D Λ(R) = D D Λ(R) ≤ D Λ(R') (Λ R')° D D Λ(R) = D Λ(R') (D Λ R')° D Λ(R) ≤ D Λ(R')`, `Λ(R')` entire and
    `(D Λ R')° D Λ R ≤ 𝟙` as the two arrows have the same members on `D`. -/
theorem corefl_comp_lam_le {W : C} {D : W ⟶ W} (hD : D ≤ 𝟙 W) {R R' : W ⟶ X} (h1 : D ≫ R ≤ D ≫ R')
    (h2 : D ≫ R' ≤ D ≫ R) : D ≫ lam R ≤ D ≫ lam R' :=
  calc D ≫ lam R = D ≫ D ≫ lam R := by rel_step [] (corefl_comp_self hD)
    _ = D ≫ 𝟙 W ≫ D ≫ lam R := by rel_step [] rfl
    _ ≤ D ≫ (lam R' ≫ (lam R')°) ≫ D ≫ lam R := by rel_step [] (lam_entire R')
    _ = D ≫ lam R' ≫ (lam R')° ≫ D ≫ D ≫ lam R := by rel_step [] (corefl_comp_self_assoc hD (lam R))
    _ = D ≫ lam R' ≫ (lam R')° ≫ D° ≫ D ≫ lam R := by rel_step [] (corefl_recip hD)
    _ = (D ≫ lam R') ≫ (D ≫ lam R')° ≫ D ≫ lam R := by rel_step [] rfl
    _ ≤ (D ≫ lam R') ≫ 𝟙 (P X) := by
        rel_step [] (recip_comp_le_id_of_mem (corefl_comp_lam_simple hD R') (corefl_comp_lam_simple hD R)
          (comp_lam_comp_mem_le h1) (comp_lam_comp_mem_le h2))
    _ = D ≫ lam R' := by rel_step [] rfl

/-- `Λ` is fixed by its restriction to a coreflexive `D`: `D R ≤ D R'`, `D R' ≤ D R ⟹ D Λ(R) = D Λ(R')`, `corefl_comp_lam_le` both
    ways as the two sides of a meet. -/
theorem corefl_comp_lam {W : C} {D : W ⟶ W} (hD : D ≤ 𝟙 W) {R R' : W ⟶ X} (h1 : D ≫ R ≤ D ≫ R')
    (h2 : D ≫ R' ≤ D ≫ R) :
    D ≫ lam R = D ≫ lam R' :=
  calc D ≫ lam R = D ≫ lam R ⊓ D ≫ lam R' := by
        rel_step [] (inf_of_le_left (corefl_comp_lam_le hD h1 h2))
    _ = D ≫ lam R' := by rel_step [] (inf_of_le_right (corefl_comp_lam_le hD h2 h1))

open DistributiveAllegory in
/-- freyd `ran_Λ_junc_recip_inl` (B&dM Prop 9.1, companion p.222): on the range of `V₁`, disjoint from that of `V₂`
    (`V₂ V₁° = ⊥`), `Λ([V₁, V₂]°) = Λ(V₁°) P(i)`: the `V₂` arm is empty there (`dom_recip_comp_sup_le`), then
    `Λ(R i) = Λ(R) P(i)`. -/
theorem ran_lam_junc_recip_inl {S V : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) {V₁ : X ⟶ V} {V₂ : Y ⟶ V}
    (hd : V₂ ≫ V₁° = ⊥) :
    dom V₁° ≫ lam (junc i j V₁ V₂)° = dom V₁° ≫ lam V₁° ≫ powerRel (mem X) (mem S) i :=
  calc dom V₁° ≫ lam (junc i j V₁ V₂)° = dom V₁° ≫ lam (V₁° ≫ i ⊔ V₂° ≫ j) := by
        rel_step [] (junc_recip (i := i) (j := j) V₁ V₂)
    _ = dom V₁° ≫ lam (V₁° ≫ i) := by
        rel_step [dom] (corefl_comp_lam (inf_le_left (a := 𝟙 V) (b := V₁° ≫ V₁°°)) (dom_recip_comp_sup_le hd)
          (comp_mono (le_refl (dom V₁°)) (le_sup_left (a := V₁° ≫ i) (b := V₂° ≫ j))))
    _ = dom V₁° ≫ lam V₁° ≫ powerRel (mem X) (mem S) i := by
        rel_step [] (lam_comp_map (ge_of_eq (IsCoproduct.inl_recip h)) (IsCoproduct.inl_simple h) V₁°)

open DistributiveAllegory in
/-- freyd `ran_Λ_junc_recip_inr`: `ran_lam_junc_recip_inl` at the swapped coproduct `(j, i)` (`junc_swap`). -/
theorem ran_lam_junc_recip_inr {S V : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) {V₁ : X ⟶ V} {V₂ : Y ⟶ V}
    (hd : V₁ ≫ V₂° = ⊥) :
    dom V₂° ≫ lam (junc i j V₁ V₂)° = dom V₂° ≫ lam V₂° ≫ powerRel (mem Y) (mem S) j :=
  calc dom V₂° ≫ lam (junc i j V₁ V₂)° = dom V₂° ≫ lam (junc j i V₂ V₁)° := by rel_step [] (junc_swap (i := i) (j := j) V₁ V₂)
    _ = dom V₂° ≫ lam V₂° ≫ powerRel (mem Y) (mem S) j := ran_lam_junc_recip_inl h.swap hd

open DistributiveAllegory in
/-- freyd `powerRel_inl_est` (B&dM Prop 10.1, p.245): `P(i) est(Q₁ + Q₂) = est(Q₁) i`, an extremum of a set of left
    summands is a left summand. `P(i) = Λ(∋ i)` (7.5), dividing by the map `i` composes `i°`, `(Q₁ + Q₂ ⊔ 𝟙) i° =
    i° (Q₁ ⊔ 𝟙)` on the coproduct, then `i` simple takes the meet out and `i (i° A / ∋) = A / ∋` as `i i° = 𝟙`. -/
theorem powerRel_inl_est {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    powerRel (mem X) (mem S) i ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) = est Q₁ ≫ i :=
  calc powerRel (mem X) (mem S) i ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) = existsImage i ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) := by
        rel_step [] (powerRel_eq_existsImage (ge_of_eq (IsCoproduct.inl_recip h)) (IsCoproduct.inl_simple h))
    _ = mem X ≫ i ⊓ ((junc i j (Q₁ ≫ i) (Q₂ ≫ j) ⊔ 𝟙 S) / (mem X ≫ i))° := by
        rel_step [existsImage] (Λ_comp_est (mem X ≫ i) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))
    _ = mem X ≫ i ⊓ ((junc i j (Q₁ ≫ i) (Q₂ ≫ j) ⊔ 𝟙 S) / i / mem X)° := by
        rel_step [] (rdiv_comp (junc i j (Q₁ ≫ i) (Q₂ ≫ j) ⊔ 𝟙 S) (mem X) i)
    _ = mem X ≫ i ⊓ ((junc i j (Q₁ ≫ i) (Q₂ ≫ j) ⊔ 𝟙 S) ≫ i° / mem X)° := by
        rel_step [] (rdiv_map (ge_of_eq (IsCoproduct.inl_recip h)) (IsCoproduct.inl_simple h) (junc i j (Q₁ ≫ i) (Q₂ ≫ j) ⊔ 𝟙 S))
    _ = mem X ≫ i ⊓ ((junc i j (Q₁ ≫ i) (Q₂ ≫ j) ≫ i° ⊔ i°) / mem X)° := by rel_step [] (sup_comp (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) (𝟙 S) i°)
    _ = mem X ≫ i ⊓ ((i° ≫ Q₁ ⊔ i°) / mem X)° := by rel_step [] (IsCoproduct.junc_comp_inl_recip h Q₁ Q₂)
    _ = mem X ≫ i ⊓ (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X)° := by rel_step [] (comp_sup i° Q₁ (𝟙 X))
    _ = (mem X ⊓ (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X)° ≫ i°) ≫ i := by
        rel_step [] (inf_comp_simple (IsCoproduct.inl_simple h) (mem X) (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X)°)
    _ = (mem X ⊓ (i ≫ (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X))°) ≫ i := by rel_step [] rfl
    _ = (mem X ⊓ ((Q₁ ⊔ 𝟙 X) / mem X)°) ≫ i := by
        rel_step [] (comp_rdiv_eq_rdiv (IsCoproduct.inl_recip h) (Q₁ ⊔ 𝟙 X) (mem X))
    _ = est Q₁ ≫ i := by rel_step [est] rfl

open DistributiveAllegory in
/-- freyd `powerRel_inr_est`: `powerRel_inl_est` at the swapped coproduct `(j, i)` (`junc_swap`). -/
theorem powerRel_inr_est {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    powerRel (mem Y) (mem S) j ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) = est Q₂ ≫ j :=
  calc powerRel (mem Y) (mem S) j ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j))
      = powerRel (mem Y) (mem S) j ≫ est (junc j i (Q₂ ≫ j) (Q₁ ≫ i)) := by rel_step [] (junc_swap (i := i) (j := j) (Q₁ ≫ i) (Q₂ ≫ j))
    _ = est Q₂ ≫ j := powerRel_inl_est h.swap Q₂ Q₁

open DistributiveAllegory in
/-- The `≤` half of `powerRel_inl_thin` (freyd `powerRel_inl_thinRel`, B&dM Ex 9.5): `X = E(i) thin(Q₁ + Q₂)` is
    `X dom X°`, `dom X° ≤ P(i° i) = P(i°) P(i)` and `X P(i°) ≤ thin(Q₁)`. -/
theorem existsImage_comp_thin_le {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≤ thin (mem X) Q₁ ≫ existsImage i :=
  calc existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))
      = (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫ (dom (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))°)° := by
        rel_step [] (dom_comp_self (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))°)
    _ = (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫ dom (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° := by
        rel_step [dom] (corefl_recip (inf_le_left (a := 𝟙 (P S)) (b := (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫ (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))°°)))
    _ ≤ (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫ powerRel (mem S) (mem S) (i° ≫ i) := by
        rel_step [] (dom_recip_le_powerRel (existsImage_comp_thin_comp_mem_le i (junc i j (Q₁ ≫ i) (Q₂ ≫ j))))
    _ = (existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫ powerRel (mem S) (mem X) i° ≫ powerRel (mem X) (mem S) i := by
        rel_step [] (powerRel_comp i° i)
    _ ≤ thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i := by
        rel_step [] (existsImage_comp_thin_comp_powerRel_le h Q₁ Q₂)
    _ = thin (mem X) Q₁ ≫ existsImage i := by
        rel_step [] (powerRel_eq_existsImage (ge_of_eq (IsCoproduct.inl_recip h)) (IsCoproduct.inl_simple h))

open DistributiveAllegory DivisionAllegory in
/-- freyd `powerRel_inl_thinRel` (B&dM Ex 9.5, companion `dp-disjoint`, p.222): `P(i) thin(Q₁ + Q₂) = thin(Q₁) P(i)`.
    `P(i) = Λ(∋ i)` is a map with `P(i) ∋ = ∋ i`. `≥`: `P(i)° thin(Q₁) P(i) ≤ thin(Q₁ + Q₂)` by the counits of the two
    divisions of `thin` and `i° Q₁° i ≤ (Q₁ + Q₂)°`. `≤`: `X = P(i) thin(Q₁ + Q₂)` is `X dom X°` with `dom X° ≤ P(i° i) =
    P(i°) P(i)` (modular law), and `X P(i°) ≤ thin(Q₁)`, as `i (Q₁ + Q₂)° i° = Q₁°`. -/
theorem powerRel_inl_thin {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) =
      thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i :=
  calc powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) = existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) := by
        rel_step [] (powerRel_eq_existsImage (ge_of_eq (IsCoproduct.inl_recip h)) (IsCoproduct.inl_simple h))
    _ = existsImage i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ⊓ thin (mem X) Q₁ ≫ existsImage i := by
        rel_step [] (inf_of_le_left (existsImage_comp_thin_le h Q₁ Q₂))
    _ = thin (mem X) Q₁ ≫ existsImage i := by
        rel_step [existsImage] (inf_of_le_right (le_lam_comp_thin (thin_comp_existsImage_comp_mem_le i Q₁)
          (recip_comp_thin_comp_existsImage_le h Q₁ Q₂)))
    _ = thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i := by
        rel_step [] (powerRel_eq_existsImage (ge_of_eq (IsCoproduct.inl_recip h)) (IsCoproduct.inl_simple h))

open DistributiveAllegory in
/-- freyd `dp_disjoint_branch` (B&dM Ex 9.5, companion `dp-disjoint`, p.222): on `ran V₁`, disjoint from `ran V₂`,
    the body over `[V₁, V₂]` thinned by `Q₁ + Q₂` is the `V₁` problem `Λ(V₁°) thin(Q₁) P(U₁) est(R)`. -/
theorem dp_disjoint_branch {S V B : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) {V₁ : X ⟶ V} {V₂ : Y ⟶ V}
    (U₁ : X ⟶ B) (U₂ : Y ⟶ B) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) (R : B ⟶ B) (hd : V₂ ≫ V₁° = ⊥) :
    dom V₁° ≫ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R =
      dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R :=
  calc dom V₁° ≫ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R
      = dom V₁° ≫ lam V₁° ≫ powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by rel_step [] (ran_lam_junc_recip_inl h hd)
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i ≫
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by rel_step [] (powerRel_inl_thin h Q₁ Q₂)
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) (i ≫ junc i j U₁ U₂) ≫ est R := by
        rel_step [] (powerRel_comp i (junc i j U₁ U₂))
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R := by rel_step [] (inl_junc h U₁ U₂)

open DistributiveAllegory in
/-- **B&dM Prop 9.1** (companion `dp-disjoint`, p.222), freyd `dp_disjoint_ranges`: when `V₁` and `V₂` have disjoint
    ranges, thinning by `Q₁ + Q₂` over `[V₁, V₂]°` runs the `V₁` problem on `ran V₁` and the `V₂` one on `ran V₂`. -/
theorem dp_disjoint {S V B : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) {V₁ : X ⟶ V} {V₂ : Y ⟶ V}
    (U₁ : X ⟶ B) (U₂ : Y ⟶ B) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) (R : B ⟶ B)
    (hd : V₂ ≫ V₁° = ⊥) (hd' : V₁ ≫ V₂° = ⊥) :
    lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R =
      dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam V₂° ≫ thin (mem Y) Q₂ ≫ powerRel (mem Y) (mem B) U₂ ≫ est R :=
  calc lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R
      = dom V₁° ≫ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
          powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R ⊔
        dom V₂° ≫ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
          powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by
        rel_step [] (eq_dom_comp_junc_of_le h (lam_comp_thin_comp_powerRel_comp_est_le (junc i j V₁ V₂)°
          (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) (junc i j U₁ U₂) R))
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
          powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by rel_step [] (dp_disjoint_branch h U₁ U₂ Q₁ Q₂ R hd)
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam (junc j i V₂ V₁)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
          powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by rel_step [] (junc_swap (i := i) (j := j) V₁ V₂)
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam (junc j i V₂ V₁)° ≫ thin (mem S) (junc j i (Q₂ ≫ j) (Q₁ ≫ i)) ≫
          powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by
        rel_step [] (junc_swap (i := i) (j := j) (Q₁ ≫ i) (Q₂ ≫ j))
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam (junc j i V₂ V₁)° ≫ thin (mem S) (junc j i (Q₂ ≫ j) (Q₁ ≫ i)) ≫
          powerRel (mem S) (mem B) (junc j i U₂ U₁) ≫ est R := by rel_step [] (junc_swap (i := i) (j := j) U₁ U₂)
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam V₂° ≫ thin (mem Y) Q₂ ≫ powerRel (mem Y) (mem B) U₂ ≫ est R := by
        rel_step [] (dp_disjoint_branch h.swap U₂ U₁ Q₂ Q₁ R hd')

end Tabular

end PowerAllegory

/-! ### `Core.Rel` is a distributive, division and power allegory: the fields, proved pointwise -/

instance : Allegory RelObj.{u} where
  recip R := flip R
  recip_recip _ := rfl
  recip_comp _ _ := Relation.flip_comp
  recip_mono := Rel.recip_mono
  comp_mono := Rel.comp_mono
  modular := Rel.modular

instance : DistributiveAllegory RelObj.{u} where
  comp_sup R _ _ := (Rel.galois_ldiv R).l_sup
  sup_comp _ _ T := (Rel.galois_rdiv T).l_sup
  comp_bot R := (Rel.galois_ldiv R).l_bot
  bot_comp S := (Rel.galois_rdiv S).l_bot

instance : DivisionAllegory RelObj.{u} where
  rdiv := Rel.rdiv
  ldiv := Rel.ldiv
  galois_rdiv := Rel.galois_rdiv
  galois_ldiv := Rel.galois_ldiv

instance : PowerAllegory RelObj.{u} where
  P Y := .of (Set Y.carrier)
  mem _ s y := y ∈ s
  lam R := Rel.graph fun a => {b | R a b}
  lam_entire _ a _ e := e ▸ ⟨_, rfl, rfl⟩
  lam_simple _ s t := fun ⟨_, h, h'⟩ => (h : s = _).trans (h' : t = _).symm
  Λ_eps_eq _ := by
    funext a b; exact propext ⟨fun ⟨s, hs, hb⟩ => by simp only [Rel.graph] at hs; subst hs; exact hb, fun h => ⟨_, rfl, h⟩⟩
  eq_lam {_ _ f} hE hS := by
    funext a s
    refine propext ⟨fun hf => Set.ext fun b => ?_, fun hs => ?_⟩
    · exact ⟨fun hb => ⟨s, hf, hb⟩, fun ⟨s', hf', hb⟩ => (hS s' s ⟨a, hf', hf⟩) ▸ hb⟩
    · obtain ⟨s', hf', -⟩ := hE a a rfl
      have : s' = s := Set.ext fun b => by
        rw [(hs : s = _), Set.mem_ofPred_eq]
        exact ⟨fun hb => ⟨s', hf', hb⟩, fun ⟨t, ht, hb⟩ => (hS t s' ⟨a, ht, hf'⟩) ▸ hb⟩
      exact this ▸ hf'

instance : Tabular RelObj.{u} where
  tabulate {X Y} R := ⟨.of {p : X.carrier × Y.carrier // R p.1 p.2}, Rel.graph (·.1.1), Rel.graph (·.1.2),
    fun p _ h => ⟨p.1.1, rfl, h ▸ rfl⟩, fun _ _ ⟨_, h1, h2⟩ => h1.trans h2.symm,
    fun p _ h => ⟨p.1.2, rfl, h ▸ rfl⟩, fun _ _ ⟨_, h1, h2⟩ => h1.trans h2.symm,
    funext fun a => funext fun b =>
      propext ⟨fun ⟨p, h1, h2⟩ => by subst h1 h2; exact p.2, fun h => ⟨⟨(a, b), h⟩, rfl, rfl⟩⟩,
    fun _ _ ⟨⟨_, h1, h2⟩, ⟨_, h3, h4⟩⟩ => Subtype.ext (Prod.ext (h1.symm.trans h2) (h3.symm.trans h4))⟩

open Allegory in
/-- In `Core.Rel` a membership `m` whose sets are told apart by their members (`m s = m t → s = t`) cancels on maps,
    `f m = g m ⟹ f = g`: the hypothesis of `DivisionAllegory.powerRel_id_of_ext`. -/
theorem RelObj.map_cancel {A X T : RelObj.{u}} {m : A ⟶ X} (hm : ∀ s t, m s = m t → s = t) {f g : T ⟶ A}
    (hfE : 𝟙 T ≤ f ≫ f°) (hfS : f° ≫ f ≤ 𝟙 A) (hgE : 𝟙 T ≤ g ≫ g°) (hgS : g° ≫ g ≤ 𝟙 A) (h : f ≫ m = g ≫ m) :
    f = g := by
  have le : ∀ {f g : T ⟶ A}, f° ≫ f ≤ 𝟙 A → 𝟙 T ≤ g ≫ g° → g° ≫ g ≤ 𝟙 A → f ≫ m = g ≫ m → f ≤ g := by
    intro f g hfS hgE hgS h t s hs
    obtain ⟨s', hg, -⟩ := hgE t t rfl
    refine hm s s' (funext fun b => propext ⟨fun hb => ?_, fun hb => ?_⟩) ▸ hg
    · obtain ⟨s'', hg'', hb''⟩ : (g ≫ m) t b := h ▸ ⟨s, hs, hb⟩
      exact (hgS s'' s' ⟨t, hg'', hg⟩ : s'' = s') ▸ hb''
    · obtain ⟨s'', hf'', hb''⟩ : (f ≫ m) t b := h ▸ ⟨s', hg, hb⟩
      exact (hfS s'' s ⟨t, hf'', hs⟩ : s'' = s) ▸ hb''
  exact le_antisymm (le hfS hgE hgS h) (le hgS hfE hfS h.symm)

/-- `≫`, `°` and `𝟙` at `RelObj` are `Relation.Comp`, `flip` and `Eq` on the root `Rel` by definition: `rel_step`'s `rel_norm`
    reads a class law at `RelObj` through these, so the law applies as stated, with no restatement on `Relation.Comp`. -/
@[rel_norm] theorem RelObj.comp_def {X Y Z : RelObj.{u}} (R : X ⟶ Y) (S : Y ⟶ Z) : R ≫ S = Relation.Comp R S := rfl

open Allegory in
@[rel_norm] theorem RelObj.recip_def {X Y : RelObj.{u}} (R : X ⟶ Y) : R° = flip R := rfl

@[rel_norm] theorem RelObj.id_def (X : RelObj.{u}) : 𝟙 X = @Eq X.carrier := rfl

/-! ### The root `Rel α β`: its coproduct, product and unit; a law the classes state (dom's, Freyd §2.13; the
  distributive and division laws) is cited at `(C := RelObj)`, read through `RelObj.comp_def`. -/

-- declares into `Rel.Core.Rel`, beside the pointwise laws these replace: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel
variable {α β γ δ : Type u}
open scoped Rel.Core.Rel

/-! ### The distributive laws and the coproduct `[R,S]` on the root `Rel α β` (Freyd §2.2, B&dM 5.9) -/

@[rel_recip] theorem recip_union (R S : Rel α β) : (R ⊔ S)° = R° ⊔ S° :=
  calc (R ⊔ S)° = R° ⊔ S° := by
        rel_step [] (DistributiveAllegory.recip_sup (C := RelObj) R S)

/-- `inl`, `inr` are the injections of the coproduct `α ⊕ β`. -/
theorem isCoproduct :
    DistributiveAllegory.IsCoproduct (C := RelObj) (X := .of α) (Y := .of β) (S := .of (α ⊕ β)) inl inr where
  inl_recip := ext fun _ _ => ⟨fun ⟨_, h, h'⟩ => Sum.inl.inj (h.symm.trans h'), fun h => h ▸ ⟨_, rfl, rfl⟩⟩
  inr_recip := ext fun _ _ => ⟨fun ⟨_, h, h'⟩ => Sum.inr.inj (h.symm.trans h'), fun h => h ▸ ⟨_, rfl, rfl⟩⟩
  inl_inr := ext fun _ _ => ⟨fun ⟨_, h, h'⟩ => Sum.inl_ne_inr (h.symm.trans h'), False.elim⟩
  cover := inl_inr_union

/-- `π₁`, `π₂` tabulate `⊤ : α ⟶ β`: `α × β` is their product. -/
theorem isProduct :
    Allegory.Tabulates (C := RelObj) (X := .of α) (Y := .of β) (T := .of (α × β)) Rel.π₁ Rel.π₂ ⊤ where
  f_entire p _ h := ⟨p.1, rfl, h ▸ rfl⟩
  f_simple _ _ := fun ⟨_, h1, h2⟩ => h1.trans h2.symm
  g_entire p _ h := ⟨p.2, rfl, h ▸ rfl⟩
  g_simple _ _ := fun ⟨_, h1, h2⟩ => h1.trans h2.symm
  eq := ext fun a b => ⟨fun _ => trivial, fun _ => ⟨(a, b), rfl, rfl⟩⟩
  joint _ _ := fun ⟨⟨_, h1, h2⟩, ⟨_, h3, h4⟩⟩ => Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)

/-- A function's graph is entire, `dom f = 𝟙`. -/
theorem dom_graph (f : α → β) : Allegory.dom (C := RelObj) (X := .of α) (Y := .of β) (graph f) = 𝟙 _ :=
  inf_of_le_left fun a _ h => ⟨f a, rfl, h ▸ rfl⟩

/-- `⟨R,S⟩` is the allegory's pair at `isProduct`, `R π₁° ⊓ S π₂°`. -/
theorem rpair_eq_pair (R : Rel γ α) (S : Rel γ β) :
    rpair R S = Allegory.pair (C := RelObj) (X := .of γ) (P := .of (α × β)) (A := .of α) (B := .of β)
      Rel.π₁ Rel.π₂ R S :=
  calc rpair R S = Allegory.pair (C := RelObj) (X := RelObj.of γ) (P := RelObj.of (α × β)) (A := RelObj.of α)
        (B := RelObj.of β) Rel.π₁ Rel.π₂ R S := by rel_step [Allegory.pair] (rpair_eq_meet_proj R S)

/-- `X ⟨R,S⟩ ⊑ ⟨X R, X S⟩` (B&dM p.93, first step of (8.3.2c)): `comp_pair_le` at `isProduct`. -/
theorem comp_rpair_le (X : Rel δ γ) (R : Rel γ α) (S : Rel γ β) : X ≫ rpair R S ≤ rpair (X ≫ R) (X ≫ S) :=
  calc X ≫ rpair R S ≤ rpair (X ≫ R) (X ≫ S) := by
        rel_step [rpair_eq_pair] (Allegory.comp_pair_le (C := RelObj) (p := Rel.π₁) (q := Rel.π₂) X R S)

/-- A simple `X` distributes over `⟨R,S⟩`: `simple_comp_pair` at `isProduct`. -/
theorem simple_comp_rpair {X : Rel δ γ} (hX : X° ≫ X ≤ 𝟙 γ) (R : Rel γ α) (S : Rel γ β) :
    X ≫ rpair R S = rpair (X ≫ R) (X ≫ S) :=
  calc X ≫ rpair R S = rpair (X ≫ R) (X ≫ S) := by
        rel_step [rpair_eq_pair] (Allegory.simple_comp_pair (C := RelObj) (p := Rel.π₁) (q := Rel.π₂) hX R S)

/-- `⟨R,S⟩` of simple `R`, `S` is simple: `pair_simple` at `isProduct`. -/
theorem rpair_simple {R : Rel γ α} {S : Rel γ β} (hR : R° ≫ R ≤ 𝟙 α) (hS : S° ≫ S ≤ 𝟙 β) :
    (rpair R S)° ≫ rpair R S ≤ 𝟙 (α × β) :=
  calc (rpair R S)° ≫ rpair R S ≤ 𝟙 (α × β) := by
        rel_step [rpair_eq_pair] (Allegory.pair_simple (C := RelObj) isProduct hR hS)

/-- `⟨R,S⟩ π₁ = R` for an entire `S`: `pair_outl` at `isProduct`, where `dom S = 𝟙`. -/
theorem rpair_fst {R : Rel γ α} {S : Rel γ β} (hS : 𝟙 γ ≤ S ≫ S°) : rpair R S ≫ Rel.π₁ = R :=
  calc rpair R S ≫ Rel.π₁ = (𝟙 γ ⊓ S ≫ S°) ≫ R := by
        rel_step [rpair_eq_pair] (Allegory.pair_outl (C := RelObj) isProduct R S)
    _ = R := by rel_step [] (inf_of_le_left hS)

/-- `⟨R,S⟩ π₂ = S` for an entire `R`: `pair_outr` at `isProduct`, where `dom R = 𝟙`. -/
theorem rpair_snd {R : Rel γ α} {S : Rel γ β} (hR : 𝟙 γ ≤ R ≫ R°) : rpair R S ≫ Rel.π₂ = S :=
  calc rpair R S ≫ Rel.π₂ = (𝟙 γ ⊓ R ≫ R°) ≫ S := by
        rel_step [rpair_eq_pair] (Allegory.pair_outr (C := RelObj) isProduct R S)
    _ = S := by rel_step [] (inf_of_le_left hR)

/-- `Λ(R ∪ S) = ⟨ΛR, ΛS⟩ cup` (B&dM p.93, (8.3.2c)): `PowerAllegory.lam_sup` at `isProduct`, through the bridge
    `graph(∪) = Λ(π₁ ∋ ⊔ π₂ ∋)`. -/
theorem lam_sup (R S : Rel α β) :
    (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of β) (R ⊔ S) : Rel α (Set β)) =
      rpair (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of β) R)
        (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of β) S) ≫ graph (fun p : Set β × Set β => p.1 ∪ p.2) := by
  rw [rpair_eq_pair, show graph (fun p : Set β × Set β => p.1 ∪ p.2) = PowerAllegory.lam (C := RelObj)
      (X := .of (Set β × Set β)) (Y := .of β) (Relation.Comp (graph Prod.fst) (PowerAllegory.mem (C := RelObj) (.of β)) ⊔
        Relation.Comp (graph Prod.snd) (PowerAllegory.mem (C := RelObj) (.of β))) from
    ext fun p s => by
      show s = p.1 ∪ p.2 ↔ _
      exact iff_of_eq (congrArg (s = ·) (Set.ext fun b => ⟨fun h => h.elim (fun h => Or.inl ⟨_, rfl, h⟩) (fun h => Or.inr ⟨_, rfl, h⟩), fun h => h.elim (fun ⟨_, e, m⟩ => Or.inl (e ▸ m)) (fun ⟨_, e, m⟩ => Or.inr (e ▸ m))⟩))]
  exact PowerAllegory.lam_sup (C := RelObj) isProduct R S


/-- A one-point type is the unit: `⊤ ≤ 𝟙` as its points are equal, `⊤` entire as it has one. -/
theorem unitObj : Allegory.UnitObj (C := RelObj) (.of PUnit) where
  top_le_id a b _ := Subsingleton.elim a b
  top_entire _ := inf_of_le_left fun _ _ h => ⟨PUnit.unit, trivial, h ▸ trivial⟩

/-- `⟨R,S⟩ (T × U) = ⟨R T, S U⟩` (B&dM (5.3)), the dual of `sumMap_junc`: absorption at `isProduct`, through the
    middle product `δ × β`. -/
theorem rpair_rprodMap {ε : Type u} (R : Rel γ α) (S : Rel γ β) (T : Rel α δ) (U : Rel β ε) :
    rpair R S ≫ rprodMap T U = rpair (R ≫ T) (S ≫ U) :=
  calc rpair R S ≫ rprodMap T U = rpair R S ≫ rpair (Rel.π₁ ≫ T) (Rel.π₂ ≫ U) := by
        rel_step [] (rpair_comp_eq_rprodMap T U)
    _ = rpair (R ≫ T) (S ≫ U) := by
        rel_step [rpair_eq_pair] (Allegory.pair_comp_prod (C := RelObj) isProduct isProduct (isProduct (α := δ) (β := β)) R S T U)

/-- `⟨R,S⟩ ⟨π₂,π₁⟩ = ⟨S,R⟩`: `Allegory.pair_swap` at `isProduct`. -/
theorem rpair_swap (R : Rel γ α) (S : Rel γ β) : rpair R S ≫ rpair Rel.π₂ Rel.π₁ = rpair S R :=
  calc rpair R S ≫ rpair Rel.π₂ Rel.π₁ = rpair S R := by
        rel_step [rpair_eq_pair] (Allegory.pair_swap (C := RelObj) isProduct isProduct R S)

/-- `inl [R,S] = R`. -/
theorem inl_junc (R : Rel α γ) (S : Rel β γ) : inl ≫ junc R S = R :=
  calc inl ≫ junc R S = R := by
        rel_step [] (DistributiveAllegory.inl_junc (C := RelObj) (Z := RelObj.of γ) isCoproduct R S)

/-- `inr [R,S] = S`. -/
theorem inr_junc (R : Rel α γ) (S : Rel β γ) : inr ≫ junc R S = S :=
  calc inr ≫ junc R S = S := by
        rel_step [] (DistributiveAllegory.inr_junc (C := RelObj) (Z := RelObj.of γ) isCoproduct R S)

/-- `[R,S] T = [R T, S T]`. -/
theorem junc_comp (R : Rel α γ) (S : Rel β γ) (T : Rel γ δ) : junc R S ≫ T = junc (R ≫ T) (S ≫ T) :=
  calc junc R S ≫ T = junc (R ≫ T) (S ≫ T) := by
        rel_step [] (DistributiveAllegory.junc_comp (C := RelObj) (S := RelObj.of (α ⊕ β)) (Z := RelObj.of γ)
          (W := RelObj.of δ) (i := inl) (j := inr) R S T)

/-- `(R + S) [T,U] = [R T, S U]`, `R + S` the sum map `[R inl, S inr]`. -/
theorem sumMap_junc {ε : Type u} (R : Rel α γ) (S : Rel β δ) (T : Rel γ ε) (U : Rel δ ε) :
    junc (R ≫ inl) (S ≫ inr) ≫ junc T U = junc (R ≫ T) (S ≫ U) :=
  calc junc (R ≫ inl) (S ≫ inr) ≫ junc T U = junc (R ≫ T) (S ≫ U) := by
        rel_step [] (DistributiveAllegory.sumMap_junc (C := RelObj) (S := RelObj.of (α ⊕ β)) (Z := RelObj.of ε)
          (i := inl) (j := inr) isCoproduct R S T U)

@[rel_recip] theorem junc_sumMap_recip (R : Rel α γ) (S : Rel β δ) :
    (junc (R ≫ inl) (S ≫ inr))° = junc (R° ≫ inl) (S° ≫ inr) :=
  calc (junc (R ≫ inl) (S ≫ inr))° = junc (R° ≫ inl) (S° ≫ inr) := by
        rel_step [] (DistributiveAllegory.junc_sumMap_recip (C := RelObj) (S := RelObj.of (α ⊕ β))
          (S' := RelObj.of (γ ⊕ δ)) (i := inl) (j := inr) (i' := inl) (j' := inr) R S)

theorem junc_eta (T : Rel (α ⊕ β) γ) : junc (inl ≫ T) (inr ≫ T) = T :=
  calc junc (inl ≫ T) (inr ≫ T) = T := by
        rel_step [] (DistributiveAllegory.junc_eta (C := RelObj) (X := RelObj.of α) (Y := RelObj.of β)
          (S := RelObj.of (α ⊕ β)) (Z := RelObj.of γ) isCoproduct T)

/-- `[R, S] = [R', S'] ↔ R = R' ∧ S = S'` (B&dM 5.9): `⟹` is `junc_inj_left`, `_right`; an Iff as `juncEq` is. -/
theorem junc_inj {R R' : Rel α γ} {S S' : Rel β γ} : junc R S = junc R' S' ↔ R = R' ∧ S = S' :=
  ⟨fun e => ⟨DistributiveAllegory.junc_inj_left (C := RelObj) (X := .of α) (Y := .of β) (S := .of (α ⊕ β)) (Z := .of γ)
      isCoproduct e, DistributiveAllegory.junc_inj_right (C := RelObj) (X := .of α) (Y := .of β) (S := .of (α ⊕ β))
      (Z := .of γ) isCoproduct e⟩, fun ⟨e₁, e₂⟩ => e₁ ▸ e₂ ▸ rfl⟩

@[rel_recip low] theorem junc_recip (R : Rel α γ) (S : Rel β γ) : (junc R S)° = (R° ≫ inl) ⊔ (S° ≫ inr) :=
  calc (junc R S)° = (R° ≫ inl) ⊔ (S° ≫ inr) := by
        rel_step [] (DistributiveAllegory.junc_recip (C := RelObj) (S := RelObj.of (α ⊕ β)) (Z := RelObj.of γ)
          (i := inl) (j := inr) R S)

/-- `[R, S]° [T, U] = R° T ⊔ S° U`: a junction conversed then a junction meet on the summands, `inl` and `inr` cancelling
    against their own junction arm. -/
theorem junc_recip_junc (R : Rel α γ) (S : Rel β γ) (T : Rel α δ) (U : Rel β δ) :
    (junc R S)° ≫ junc T U = R° ≫ T ⊔ S° ≫ U :=
  calc (junc R S)° ≫ junc T U = ((R° ≫ inl) ⊔ (S° ≫ inr)) ≫ junc T U := by rel_step [] (junc_recip R S)
    _ = R° ≫ inl ≫ junc T U ⊔ S° ≫ inr ≫ junc T U := by
        rel_step [] (DistributiveAllegory.sup_comp (C := RelObj) (R° ≫ inl) (S° ≫ inr) (junc T U))
    _ = R° ≫ T ⊔ S° ≫ inr ≫ junc T U := by rel_step [] (inl_junc T U)
    _ = R° ≫ T ⊔ S° ≫ U := by rel_step [] (inr_junc T U)

@[gcongr] theorem junc_mono {R R' : Rel α γ} {S S' : Rel β γ} (hR : R ≤ R') (hS : S ≤ S') : junc R S ≤ junc R' S' :=
  calc junc R S ≤ junc R' S' := by
        rel_step [] (DistributiveAllegory.junc_mono (C := RelObj) (S := RelObj.of (α ⊕ β)) (Z := RelObj.of γ)
          (i := inl) (j := inr) hR hS)

/-- `[R ∪ R', S ∪ S'] = [R, S] ∪ [R', S']`: the coproduct of relations keeps joins. -/
theorem junc_sup (R R' : Rel α γ) (S S' : Rel β γ) : junc (R ⊔ R') (S ⊔ S') = junc R S ⊔ junc R' S' :=
  calc junc (R ⊔ R') (S ⊔ S') = junc R S ⊔ junc R' S' := by
        rel_step [] (DistributiveAllegory.junc_sup (C := RelObj) (S := RelObj.of (α ⊕ β)) (Z := RelObj.of γ)
          (i := inl) (j := inr) R R' S S')

/-- `[⟨R₁,S₁⟩, ⟨R₂,S₂⟩] = ⟨[R₁,R₂], [S₁,S₂]⟩` (B&dM Ex 5.13): `DistributiveAllegory.junc_pair` at `isCoproduct`,
    `isProduct`. -/
theorem junc_rpair (R₁ : Rel α γ) (S₁ : Rel α δ) (R₂ : Rel β γ) (S₂ : Rel β δ) :
    junc (rpair R₁ S₁) (rpair R₂ S₂) = rpair (junc R₁ R₂) (junc S₁ S₂) :=
  calc junc (rpair R₁ S₁) (rpair R₂ S₂) = rpair (junc R₁ R₂) (junc S₁ S₂) := by
        rel_step [rpair_eq_pair] (DistributiveAllegory.junc_pair (C := RelObj) (S := RelObj.of (α ⊕ β)) (P := RelObj.of (γ × δ))
          (p := Rel.π₁) (q := Rel.π₂) isCoproduct R₁ S₁ R₂ S₂)

/-- A coreflexive is below `𝟙`: `corefl P ⊑ 𝟙`, the set-model fact every coreflexive class law at `RelObj` needs. -/
theorem corefl_le_id (P : α → Prop) : corefl P ≤ 𝟙 α := fun _ _ h => h.1

/-- `corefl P` is its own converse; the root shape `flip`, as `rel_hom` rewrites with it. -/
theorem corefl_recip (P : α → Prop) : flip (corefl P) = corefl P :=
  calc flip (corefl P) = corefl P := by rel_step [] (Allegory.corefl_recip (C := RelObj) (corefl_le_id P))

/-- A coreflexive is idempotent: `C C = C` -/
theorem corefl_comp_self (P : α → Prop) : Relation.Comp (corefl P) (corefl P) = corefl P :=
  calc Relation.Comp (corefl P) (corefl P) = corefl P := by rel_step [] (Allegory.corefl_comp_self (C := RelObj) (corefl_le_id P))

/-- `C (C R) = C R`, the idempotence a right-associated chain meets (`⊤(A,X) X.U` reads `X`'s universe twice) -/
theorem corefl_comp_self_assoc (P : α → Prop) (R : Rel α β) :
    Relation.Comp (corefl P) (Relation.Comp (corefl P) R) = Relation.Comp (corefl P) R :=
  calc Relation.Comp (corefl P) (Relation.Comp (corefl P) R) = Relation.Comp (corefl P) R := by
        rel_step [] (corefl_comp_self P)

/-- `⊤ : γ ⟶ α` is entire on the right from an inhabited `γ`: `𝟙 ⊑ ⊤° ⊤`, a set-model fact (a point of `γ`). -/
theorem id_le_recip_top_comp_top (α γ : Type u) [Nonempty γ] : 𝟙 α ≤ Relation.Comp (flip (⊤ : Rel γ α)) ⊤ :=
  fun _ _ h => h ▸ ⟨Classical.arbitrary γ, trivial, trivial⟩

/-- `ran(⊤ C) = C` from an inhabited `γ`: an object's universe def `X.U`, read as `ran(⊤(1,X))`, means `X.U` -/
theorem ran_top_corefl [Nonempty γ] (P : α → Prop) :
    (@Eq α ⊓ Relation.Comp (corefl P) (Relation.Comp (flip (⊤ : Rel γ α)) (Relation.Comp (⊤ : Rel γ α) (corefl P)))) =
      corefl P :=
  calc @Eq α ⊓ Relation.Comp (corefl P) (Relation.Comp (flip (⊤ : Rel γ α)) (Relation.Comp (⊤ : Rel γ α) (corefl P))) =
      corefl P := by rel_step [] (Allegory.id_inf_corefl_comp (C := RelObj) (corefl_le_id P) (id_le_recip_top_comp_top α γ))

end Rel
end Rel.Core
