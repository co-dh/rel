module

public import Rel.Core.Cat
public import Rel.Core.Div
public import Rel.Core.Relator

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
  lam_up {X Y : C} {R : X ⟶ Y} {f : X ⟶ P Y} (hE : 𝟙 X ≤ f ≫ recip f) (hS : recip f ≫ f ≤ 𝟙 (P Y)) :
    f = lam R ↔ f ≫ mem Y = R

namespace Allegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [Allegory C] {X Y Z : C}

scoped postfix:max "°" => Allegory.recip

/-- `𝟙° = 𝟙`. -/
theorem recip_id : (𝟙 X)° = 𝟙 X :=
  calc (𝟙 X)° = (𝟙 X)° ≫ 𝟙 X := (Category.comp_id _).symm
    _ = (𝟙 X)° ≫ (𝟙 X)°° := congrArg ((𝟙 X)° ≫ ·) (recip_recip _).symm
    _ = ((𝟙 X)° ≫ 𝟙 X)° := (recip_comp _ _).symm
    _ = (𝟙 X)°° := congrArg recip (Category.comp_id _)
    _ = 𝟙 X := recip_recip _

/-- `R ≤ S°` iff `R° ≤ S`: `°` is its own adjoint. -/
theorem le_recip_iff {R : X ⟶ Y} {S : Y ⟶ X} : R ≤ S° ↔ R° ≤ S :=
  ⟨fun h => recip_recip S ▸ recip_mono h, fun h => recip_recip R ▸ recip_mono h⟩

/-- `(R ⊓ S)° = R° ⊓ S°`. -/
theorem recip_inf (R S : X ⟶ Y) : (R ⊓ S)° = R° ⊓ S° :=
  le_antisymm (le_inf (recip_mono inf_le_left) (recip_mono inf_le_right))
    (le_recip_iff.2 (le_inf (by simpa only [recip_recip] using recip_mono (inf_le_left (a := R°) (b := S°)))
      (by simpa only [recip_recip] using recip_mono (inf_le_right (a := R°) (b := S°)))))

/-- The modular law, mirrored: `R S ⊓ T ≤ R (S ⊓ R° T)` (the converse of `modular` at `S°`, `R°`, `T°`). -/
theorem modular' (R : X ⟶ Y) (S : Y ⟶ Z) (T : X ⟶ Z) : (R ≫ S) ⊓ T ≤ R ≫ (S ⊓ (R° ≫ T)) :=
  calc (R ≫ S) ⊓ T = ((S° ≫ R°) ⊓ T°)° := by rw [recip_inf, recip_comp, recip_recip, recip_recip, recip_recip]
    _ ≤ ((S° ⊓ (T° ≫ R°°)) ≫ R°)° := recip_mono (modular _ _ _)
    _ = R ≫ (S ⊓ (R° ≫ T)) := by rw [recip_comp, recip_inf, recip_comp, recip_recip, recip_recip, recip_recip]

/-- The domain `dom R = 𝟙 ⊓ R R°` (B&dM 4.2, Freyd §2.13). -/
def dom (R : X ⟶ Y) : X ⟶ X := 𝟙 X ⊓ (R ≫ R°)

/-- `𝟙 ⊓ R T ≤ dom R` for any `T`: below `𝟙`, and by `modular'` below `R R°`. -/
theorem id_inf_comp_le_dom (R : X ⟶ Y) (T : Y ⟶ X) : 𝟙 X ⊓ (R ≫ T) ≤ dom R :=
  le_inf inf_le_left <|
    calc 𝟙 X ⊓ (R ≫ T) = (R ≫ T) ⊓ 𝟙 X := inf_comm _ _
      _ ≤ R ≫ (T ⊓ (R° ≫ 𝟙 X)) := modular' _ _ _
      _ ≤ R ≫ (R° ≫ 𝟙 X) := comp_mono le_rfl inf_le_right
      _ = R ≫ R° := by rw [Category.comp_id]

/-- `dom (R S) ≤ dom R`: `id_inf_comp_le_dom` at `T = S (R S)°`. -/
theorem dom_comp_le (R : X ⟶ Y) (S : Y ⟶ Z) : dom (R ≫ S) ≤ dom R :=
  calc dom (R ≫ S) = 𝟙 X ⊓ (R ≫ (S ≫ (R ≫ S)°)) := by rw [dom, Category.assoc]
    _ ≤ dom R := id_inf_comp_le_dom _ _

/-- Composition subdistributes over meets: `R (S ⊓ T) ≤ R S ⊓ R T`, as composition is monotone. -/
theorem comp_inf_le (R : X ⟶ Y) (S T : Y ⟶ Z) : R ≫ (S ⊓ T) ≤ (R ≫ S) ⊓ (R ≫ T) :=
  le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)

/-- `dom` is monotone: `R ≤ S ⟹ dom R ≤ dom S`, as `R R°` is monotone in `R`. -/
theorem dom_mono {R S : X ⟶ Y} (h : R ≤ S) : dom R ≤ dom S :=
  inf_le_inf_left _ (comp_mono h (recip_mono h))

/-- `dom R R = R`: `≤` is `dom R ≤ 𝟙`, `≥` the modular law at `𝟙`, `R`, `R`. -/
theorem dom_comp_self (R : X ⟶ Y) : dom R ≫ R = R :=
  le_antisymm
    (calc dom R ≫ R ≤ 𝟙 X ≫ R := comp_mono inf_le_left le_rfl
      _ = R := Category.id_comp _)
    (calc R = (𝟙 X ≫ R) ⊓ R := by rw [Category.id_comp, inf_idem]
      _ ≤ (𝟙 X ⊓ (R ≫ R°)) ≫ R := modular _ _ _
      _ = dom R ≫ R := rfl)

/-- An `R` above `𝟙` is entire: `𝟙 ≤ R ⟹ dom R = 𝟙`. -/
theorem dom_eq_id_of_id_le {R : X ⟶ X} (h : 𝟙 X ≤ R) : dom R = 𝟙 X :=
  inf_of_le_left <|
    calc 𝟙 X = 𝟙 X ≫ (𝟙 X)° := by rw [recip_id, Category.comp_id]
      _ ≤ R ≫ R° := comp_mono h (recip_mono h)

/-- Locality: `dom (R dom S) = dom (R S)`; `≥` is `dom_comp_le` at `R dom S`, `S`, `≤` bounds `dom S` by `S S°` and `𝟙`. -/
theorem dom_comp_dom (R : X ⟶ Y) (S : Y ⟶ Z) : dom (R ≫ dom S) = dom (R ≫ S) :=
  le_antisymm
    (calc dom (R ≫ dom S) = 𝟙 X ⊓ (R ≫ dom S ≫ (dom S)° ≫ R°) := by rw [dom, recip_comp, Category.assoc]
      _ ≤ 𝟙 X ⊓ (R ≫ (S ≫ S°) ≫ 𝟙 Y ≫ R°) :=
        inf_le_inf_left _ (comp_mono le_rfl (comp_mono inf_le_right (comp_mono ((recip_mono inf_le_left).trans recip_id.le) le_rfl)))
      _ = dom (R ≫ S) := by rw [dom, recip_comp, Category.id_comp, Category.assoc, Category.assoc])
    (calc dom (R ≫ S) = dom ((R ≫ dom S) ≫ S) := by rw [Category.assoc, dom_comp_self]
      _ ≤ dom (R ≫ dom S) := dom_comp_le _ _)

/-- A domain moves past `S` as the domain of `S° R`: `dom R S ≤ S dom (S° R)`; `dom R ≤ 𝟙 ⊓ R R°` under `S`,
    then the modular law at `S`, `𝟙`, `R R° S`. -/
theorem dom_comp_le_comp_dom (R : X ⟶ Y) (S : X ⟶ Z) : dom R ≫ S ≤ S ≫ dom (S° ≫ R) :=
  calc dom R ≫ S ≤ (S ≫ 𝟙 Z) ⊓ (R ≫ R° ≫ S) := le_inf
        ((comp_mono inf_le_left le_rfl).trans (by rw [Category.id_comp, Category.comp_id]))
        ((comp_mono inf_le_right le_rfl).trans (Category.assoc _ _ _).le)
    _ ≤ S ≫ (𝟙 Z ⊓ (S° ≫ R ≫ R° ≫ S)) := modular' _ _ _
    _ = S ≫ dom (S° ≫ R) := by rw [dom, recip_comp, recip_recip, Category.assoc]

/-- `dom R` commutes with `S` when `S° R ⊑ R T`: the domain law, then `dom (S° R) ⊑ dom (R T) ⊑ dom R`. -/
theorem dom_comp_le_comp_dom_of {R : X ⟶ Y} {S : X ⟶ X} {T : Y ⟶ Y} (h : S° ≫ R ≤ R ≫ T) : dom R ≫ S ≤ S ≫ dom R :=
  calc dom R ≫ S ≤ S ≫ dom (S° ≫ R) := dom_comp_le_comp_dom R S
    _ ≤ S ≫ dom (R ≫ T) := comp_mono le_rfl (dom_mono h)
    _ ≤ S ≫ dom R := comp_mono le_rfl (dom_comp_le R T)

/-- An entire `S` (`dom S = 𝟙`) keeps the domain: `dom (R S) = dom R`, locality at `dom S = 𝟙`. -/
theorem dom_comp_entire (R : X ⟶ Y) {S : Y ⟶ Z} (hS : dom S = 𝟙 Y) : dom (R ≫ S) = dom R := by
  rw [← dom_comp_dom, hS, Category.comp_id]

/-- A simple `R` whose composite `R S` is entire lands in `dom S`: `R ⊑ R dom(S)` (Freyd §2.13); the domain moves past
    `R` as `dom (R° R S)` (`dom_comp_le_comp_dom`), and `R° R ⊑ 𝟙`. -/
theorem le_comp_dom {R : X ⟶ Y} (S : Y ⟶ Z) (hs : R° ≫ R ≤ 𝟙 Y) (h : dom (R ≫ S) = 𝟙 X) : R ≤ R ≫ dom S :=
  calc R = dom (R ≫ S) ≫ R := by rw [h, Category.id_comp]
    _ ≤ R ≫ dom (R° ≫ R ≫ S) := dom_comp_le_comp_dom _ _
    _ ≤ R ≫ dom (𝟙 Y ≫ S) := comp_mono le_rfl (dom_mono (by rw [← Category.assoc]; exact comp_mono hs le_rfl))
    _ = R ≫ dom S := by rw [Category.id_comp]

/-- A coreflexive is idempotent: `C ≤ 𝟙 ⟹ C C = C`; `≥` reads `C = dom C C` with `dom C ≤ C C° ≤ C`. -/
theorem corefl_comp_self {C : X ⟶ X} (h : C ≤ 𝟙 X) : C ≫ C = C :=
  le_antisymm
    (calc C ≫ C ≤ C ≫ 𝟙 X := comp_mono le_rfl h
      _ = C := Category.comp_id _)
    (calc C = dom C ≫ C := (dom_comp_self C).symm
      _ ≤ (C ≫ C°) ≫ C := comp_mono inf_le_right le_rfl
      _ ≤ (C ≫ 𝟙 X) ≫ C := comp_mono (comp_mono le_rfl ((recip_mono h).trans recip_id.le)) le_rfl
      _ = C ≫ C := by rw [Category.comp_id])

/-- A coreflexive is its own converse: `C ≤ 𝟙 ⟹ C° = C`; `C ≤ C°` reads `C = dom C C ≤ (C C°) C`, then `C ≤ 𝟙` twice,
    and `C° ≤ C` is its converse. -/
theorem corefl_recip {C : X ⟶ X} (h : C ≤ 𝟙 X) : C° = C :=
  have hle : C ≤ C° :=
    calc C = dom C ≫ C := (dom_comp_self C).symm
      _ ≤ (C ≫ C°) ≫ C := comp_mono inf_le_right le_rfl
      _ ≤ (𝟙 X ≫ C°) ≫ 𝟙 X := comp_mono (comp_mono h le_rfl) h
      _ = C° := by rw [Category.id_comp, Category.comp_id]
  le_antisymm ((recip_mono hle).trans (recip_recip C).le) hle

/-- A coreflexive `P` below a self-converse `S`'s commutation commutes with it: `(P S)° = S P`. -/
theorem corefl_comp_eq_of_le {P S : X ⟶ X} (hP : P ≤ 𝟙 X) (hS : S° = S) (h : P ≫ S ≤ S ≫ P) : P ≫ S = S ≫ P :=
  le_antisymm h (by simpa only [recip_comp, hS, corefl_recip hP] using recip_mono h)

/-- Two coreflexives that commute with `S` commute as their meet: `A ⊓ B = (A ⊓ B)(A ⊓ B) ⊑ A B ⊑ A ⊓ B`. -/
theorem corefl_inf_comp_le {A B : X ⟶ X} {S : X ⟶ X} (hA : A ≤ 𝟙 X) (hB : B ≤ 𝟙 X) (hAS : A ≫ S ≤ S ≫ A)
    (hBS : B ≫ S ≤ S ≫ B) : (A ⊓ B) ≫ S ≤ S ≫ (A ⊓ B) :=
  calc (A ⊓ B) ≫ S = ((A ⊓ B) ≫ (A ⊓ B)) ≫ S := by rw [corefl_comp_self (inf_le_left.trans hA)]
    _ ≤ (A ≫ B) ≫ S := comp_mono (comp_mono inf_le_left inf_le_right) le_rfl
    _ = A ≫ B ≫ S := Category.assoc _ _ _
    _ ≤ A ≫ S ≫ B := comp_mono le_rfl hBS
    _ = (A ≫ S) ≫ B := (Category.assoc _ _ _).symm
    _ ≤ (S ≫ A) ≫ B := comp_mono hAS le_rfl
    _ = S ≫ A ≫ B := Category.assoc _ _ _
    _ ≤ S ≫ (A ⊓ B) := comp_mono le_rfl (le_inf ((comp_mono le_rfl hB).trans (Category.comp_id A).le)
        ((comp_mono hA le_rfl).trans (Category.id_comp B).le))

/-- A coreflexive guarding an `R` above `𝟙` on both sides keeps only itself below `𝟙`: `C ≤ 𝟙`, `𝟙 ≤ T ⟹
    𝟙 ⊓ C T C = C`; `≤` is the modular law, `≥` is `C = C 𝟙 C` (`ran(⊤ C) = C` at `T = ⊤°⊤`). -/
theorem id_inf_corefl_comp {C T : X ⟶ X} (hC : C ≤ 𝟙 X) (hT : 𝟙 X ≤ T) : 𝟙 X ⊓ (C ≫ T ≫ C) = C :=
  le_antisymm
    (calc 𝟙 X ⊓ (C ≫ T ≫ C) = (C ≫ T ≫ C) ⊓ 𝟙 X := inf_comm _ _
      _ ≤ C ≫ ((T ≫ C) ⊓ (C° ≫ 𝟙 X)) := modular' _ _ _
      _ ≤ C ≫ (C° ≫ 𝟙 X) := comp_mono le_rfl inf_le_right
      _ ≤ C ≫ (𝟙 X ≫ 𝟙 X) := comp_mono le_rfl (comp_mono ((recip_mono hC).trans recip_id.le) le_rfl)
      _ = C := by rw [Category.id_comp, Category.comp_id])
    (le_inf hC
      (calc C = C ≫ 𝟙 X ≫ C := by rw [Category.id_comp, corefl_comp_self hC]
        _ ≤ C ≫ T ≫ C := comp_mono le_rfl (comp_mono hT le_rfl)))

/-- `(f, g)` tabulates `R` (Freyd §2.14): `f`, `g` are maps (entire, simple), jointly monic, and `f° g = R`. A product
    of `X`, `Y` is a tabulation of `⊤ : X ⟶ Y` (B&dM 5.1, Freyd §2.15); `Tabular` asks one for every `R`. -/
structure Tabulates {T : C} (f : T ⟶ X) (g : T ⟶ Y) (R : X ⟶ Y) : Prop where
  f_entire : 𝟙 T ≤ f ≫ f°
  f_simple : f° ≫ f ≤ 𝟙 X
  g_entire : 𝟙 T ≤ g ≫ g°
  g_simple : g° ≫ g ≤ 𝟙 Y
  eq : f° ≫ g = R
  joint : f ≫ f° ⊓ g ≫ g° ≤ 𝟙 T

/-- `(g, f)` tabulates `R°` when `(f, g)` tabulates `R`. -/
theorem Tabulates.swap {T : C} {f : T ⟶ X} {g : T ⟶ Y} {R : X ⟶ Y} (h : Tabulates f g R) : Tabulates g f R° :=
  ⟨h.g_entire, h.g_simple, h.f_entire, h.f_simple, by rw [← h.eq, recip_comp, recip_recip], (inf_comm (g ≫ g°) (f ≫ f°)).trans_le h.joint⟩

/-- The pair `⟨𝟙, R⟩ = p° ⊓ R q°` through the first projection is `dom R` (B&dM 4.2): `p`, `q` simple and `R ≤ p° q`
    (the projections of a product). `≤`: below `p° p ≤ 𝟙`, and below `𝟙` the modular law gives `g g° ≤ R q° q R°`;
    `≥`: `R ≤ g q` (modular law), so `dom R ≤ dom g ≤ g g° ≤ g p`. -/
theorem meet_recip_comp_eq_dom {W : C} {p : W ⟶ X} {q : W ⟶ Y} (hp : p° ≫ p ≤ 𝟙 X) (hq : q° ≫ q ≤ 𝟙 Y)
    {R : X ⟶ Y} (hR : R ≤ p° ≫ q) : (p° ⊓ R ≫ q°) ≫ p = dom R :=
  have hc : (p° ⊓ R ≫ q°) ≫ p ≤ 𝟙 X :=
    calc (p° ⊓ R ≫ q°) ≫ p ≤ p° ≫ p := comp_mono inf_le_left le_rfl
      _ ≤ 𝟙 X := hp
  have hg : R ≤ (p° ⊓ R ≫ q°) ≫ q :=
    calc R = p° ≫ q ⊓ R := (inf_of_le_right hR).symm
      _ ≤ (p° ⊓ R ≫ q°) ≫ q := modular _ _ _
  le_antisymm
    (le_inf hc <|
      calc (p° ⊓ R ≫ q°) ≫ p = (p° ⊓ R ≫ q°) ≫ p ⊓ 𝟙 X := (inf_of_le_left hc).symm
        _ ≤ (p° ⊓ R ≫ q°) ≫ (p ⊓ (p° ⊓ R ≫ q°)° ≫ 𝟙 X) := modular' _ _ _
        _ ≤ (R ≫ q°) ≫ (R ≫ q°)° :=
            comp_mono inf_le_right (inf_le_right.trans ((Category.comp_id _).le.trans (recip_mono inf_le_right)))
        _ = R ≫ (q° ≫ q) ≫ R° := by rw [recip_comp, recip_recip, Category.assoc, Category.assoc]
        _ ≤ R ≫ 𝟙 Y ≫ R° := comp_mono le_rfl (comp_mono hq le_rfl)
        _ = R ≫ R° := by rw [Category.id_comp])
    (calc dom R ≤ 𝟙 X ⊓ ((p° ⊓ R ≫ q°) ≫ q) ≫ ((p° ⊓ R ≫ q°) ≫ q)° := inf_le_inf_left _ (comp_mono hg (recip_mono hg))
      _ ≤ dom (p° ⊓ R ≫ q°) := dom_comp_le _ _
      _ ≤ (p° ⊓ R ≫ q°) ≫ (p° ⊓ R ≫ q°)° := inf_le_right
      _ ≤ (p° ⊓ R ≫ q°) ≫ p := comp_mono le_rfl ((recip_mono inf_le_left).trans (recip_recip p).le))

end Allegory

namespace DistributiveAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, DistribLattice (X ⟶ Y)] [∀ X Y : C, OrderBot (X ⟶ Y)]
  [DistributiveAllegory C] {S S' X Y X' Y' Z W : C}
open Allegory

/-- `(R ⊔ S)° = R° ⊔ S°`, the dual of `recip_inf`. -/
theorem recip_sup (R S : X ⟶ Y) : (R ⊔ S)° = R° ⊔ S° :=
  -- `≥`: `°` is monotone; `≤`: `R ⊔ S ≤ (R° ⊔ S°)°` (each `R = R°°`), then `°` once more
  calc (R ⊔ S)° = (R ⊔ S)° ⊔ (R° ⊔ S°) := Eq.symm (sup_of_le_left (sup_le (recip_mono le_sup_left) (recip_mono le_sup_right)))
    _ = R° ⊔ S° := sup_of_le_right (le_trans
      (recip_mono (sup_le (le_trans (ge_of_eq (recip_recip R)) (recip_mono le_sup_left))
        (le_trans (ge_of_eq (recip_recip S)) (recip_mono le_sup_right))))
      (le_of_eq (recip_recip _)))

/-- `⊥° = ⊥`. -/
theorem recip_bot : (⊥ : X ⟶ Y)° = ⊥ :=
  calc (⊥ : X ⟶ Y)° = (⊥ : X ⟶ Y)° ⊔ ⊥ := Eq.symm (sup_bot_eq _)
    -- `⊥ ≤ ⊥°`, so `⊥° ≤ ⊥°° = ⊥`
    _ = ⊥ := sup_of_le_right (le_trans (recip_mono bot_le) (le_of_eq (recip_recip _)))

/-- `i`, `j` inject `X`, `Y` into their coproduct `S` (B&dM 5.9, Freyd §2.215): each is undone by its converse,
    the two are disjoint, and together they cover `S`. -/
structure IsCoproduct (i : X ⟶ S) (j : Y ⟶ S) : Prop where
  inl_recip : i ≫ i° = 𝟙 X
  inr_recip : j ≫ j° = 𝟙 Y
  inl_inr : i ≫ j° = ⊥
  cover : i° ≫ i ⊔ j° ≫ j = 𝟙 S

/-- `j i° = ⊥`: the converse of `inl_inr`. -/
theorem IsCoproduct.inr_inl {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) : j ≫ i° = ⊥ :=
  calc j ≫ i° = j°° ≫ i° := eq_whisker (Eq.symm (recip_recip j)) i°
    _ = (i ≫ j°)° := Eq.symm (recip_comp i j°)
    _ = ⊥° := congrArg recip h.inl_inr
    _ = ⊥ := recip_bot

/-- `(j, i)` is a coproduct when `(i, j)` is: the axioms are symmetric, `cover` up to `sup_comm`. -/
theorem IsCoproduct.swap {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) : IsCoproduct j i :=
  ⟨h.inr_recip, h.inl_recip, h.inr_inl, (sup_comm _ _).trans h.cover⟩

/-- `dom (A ⊔ B) = dom A ⊔ dom B` (Freyd §2.2): `≤` distributes `𝟙 ⊓ ·` over `A (A ⊔ B)° ⊔ B (A ⊔ B)°`, each
    meet bounded by `id_inf_comp_le_dom`; `≥` is `dom` monotone. -/
theorem dom_sup (A B : X ⟶ Y) : dom (A ⊔ B) = dom A ⊔ dom B :=
  calc dom (A ⊔ B) = 𝟙 X ⊓ (A ⊔ B) ≫ (A ⊔ B)° := rfl
    _ = 𝟙 X ⊓ (A ≫ (A ⊔ B)° ⊔ B ≫ (A ⊔ B)°) := le_antisymm (inf_le_inf_left (𝟙 X) (le_of_eq (sup_comp A B (A ⊔ B)°))) (inf_le_inf_left (𝟙 X) (ge_of_eq (sup_comp A B (A ⊔ B)°)))
    _ = 𝟙 X ⊓ (A ≫ (A ⊔ B)°) ⊔ 𝟙 X ⊓ (B ≫ (A ⊔ B)°) := inf_sup_left _ _ _
    -- each meet is below a domain (`id_inf_comp_le_dom`), and each domain below its meet (`A A° ≤ A (A ⊔ B)°`)
    _ = dom A ⊔ dom B := le_antisymm (sup_le_sup (id_inf_comp_le_dom _ _) (id_inf_comp_le_dom _ _))
      (sup_le_sup (inf_le_inf_left _ (comp_mono le_rfl (recip_mono le_sup_left)))
        (inf_le_inf_left _ (comp_mono le_rfl (recip_mono le_sup_right))))

/-- A relation below `(A ⊔ B) K` splits by the domains of `A` and `B`: `V = dom A V ⊔ dom B V`; `≤` is
    `V = dom V V` with `dom V ≤ dom (A ⊔ B)` and `dom_sup`, `≥` holds as a domain is below `𝟙`. -/
theorem eq_dom_comp_sup_of_le {A B : X ⟶ Y} {K : Y ⟶ Z} {V : X ⟶ Z} (h : V ≤ (A ⊔ B) ≫ K) :
    V = dom A ≫ V ⊔ dom B ≫ V :=
  calc V = dom V ≫ V := Eq.symm (dom_comp_self V)
    -- `≤`: `dom V ≤ dom (A ⊔ B)` and `dom_sup`; `≥`: a domain is below `𝟙`
    _ = dom A ≫ V ⊔ dom B ≫ V := le_antisymm
      (le_trans (comp_mono (le_trans (dom_mono h) (dom_comp_le _ _)) le_rfl)
        (le_of_eq (Eq.trans (eq_whisker (dom_sup A B) V) (sup_comp _ _ _))))
      (sup_le (le_trans (comp_mono inf_le_left le_rfl) (le_trans (le_of_eq (Category.id_comp V)) (ge_of_eq (dom_comp_self V))))
        (le_trans (comp_mono inf_le_left le_rfl) (le_trans (le_of_eq (Category.id_comp V)) (ge_of_eq (dom_comp_self V)))))

/-- `[R, T] = i° R ⊔ j° T` (B&dM 5.9), over the injections `i`, `j`. -/
def junc (i : X ⟶ S) (j : Y ⟶ S) (R : X ⟶ Z) (T : Y ⟶ Z) : S ⟶ Z := i° ≫ R ⊔ j° ≫ T

variable {i : X ⟶ S} {j : Y ⟶ S}

/-- `[R, T] U = [R U, T U]`. -/
theorem junc_comp (R : X ⟶ Z) (T : Y ⟶ Z) (U : Z ⟶ W) : junc i j R T ≫ U = junc i j (R ≫ U) (T ≫ U) :=
  calc junc i j R T ≫ U = (i° ≫ R) ≫ U ⊔ (j° ≫ T) ≫ U := sup_comp _ _ _
    _ = i° ≫ R ≫ U ⊔ j° ≫ T ≫ U := le_antisymm (sup_le_sup (le_of_eq (Category.assoc _ _ _)) (le_of_eq (Category.assoc _ _ _))) (sup_le_sup (ge_of_eq (Category.assoc _ _ _)) (ge_of_eq (Category.assoc _ _ _)))
    _ = junc i j (R ≫ U) (T ≫ U) := rfl

/-- `i [R, T] = R`. -/
theorem inl_junc (h : IsCoproduct i j) (R : X ⟶ Z) (T : Y ⟶ Z) : i ≫ junc i j R T = R :=
  calc i ≫ junc i j R T = i ≫ (i° ≫ R ⊔ j° ≫ T) := rfl
    _ = i ≫ i° ≫ R ⊔ i ≫ j° ≫ T := comp_sup _ _ _
    _ = (i ≫ i°) ≫ R ⊔ (i ≫ j°) ≫ T := le_antisymm (sup_le_sup (le_of_eq (Eq.symm (Category.assoc _ _ _))) (le_of_eq (Eq.symm (Category.assoc _ _ _)))) (sup_le_sup (ge_of_eq (Eq.symm (Category.assoc _ _ _))) (ge_of_eq (Eq.symm (Category.assoc _ _ _))))
    _ = 𝟙 X ≫ R ⊔ ⊥ ≫ T := le_antisymm (sup_le_sup (le_of_eq (eq_whisker h.inl_recip R)) (le_of_eq (eq_whisker h.inl_inr T))) (sup_le_sup (ge_of_eq (eq_whisker h.inl_recip R)) (ge_of_eq (eq_whisker h.inl_inr T)))
    _ = R ⊔ ⊥ := le_antisymm (sup_le_sup (le_of_eq (Category.id_comp R)) (le_of_eq (bot_comp T))) (sup_le_sup (ge_of_eq (Category.id_comp R)) (ge_of_eq (bot_comp T)))
    _ = R := sup_bot_eq R

/-- `j [R, T] = T`. -/
theorem inr_junc (h : IsCoproduct i j) (R : X ⟶ Z) (T : Y ⟶ Z) : j ≫ junc i j R T = T :=
  calc j ≫ junc i j R T = j ≫ (i° ≫ R ⊔ j° ≫ T) := rfl
    _ = j ≫ i° ≫ R ⊔ j ≫ j° ≫ T := comp_sup _ _ _
    _ = (j ≫ i°) ≫ R ⊔ (j ≫ j°) ≫ T := le_antisymm (sup_le_sup (le_of_eq (Eq.symm (Category.assoc _ _ _))) (le_of_eq (Eq.symm (Category.assoc _ _ _)))) (sup_le_sup (ge_of_eq (Eq.symm (Category.assoc _ _ _))) (ge_of_eq (Eq.symm (Category.assoc _ _ _))))
    _ = ⊥ ≫ R ⊔ 𝟙 Y ≫ T := le_antisymm (sup_le_sup (le_of_eq (eq_whisker h.inr_inl R)) (le_of_eq (eq_whisker h.inr_recip T))) (sup_le_sup (ge_of_eq (eq_whisker h.inr_inl R)) (ge_of_eq (eq_whisker h.inr_recip T)))
    _ = ⊥ ⊔ T := le_antisymm (sup_le_sup (le_of_eq (bot_comp R)) (le_of_eq (Category.id_comp T))) (sup_le_sup (ge_of_eq (bot_comp R)) (ge_of_eq (Category.id_comp T)))
    _ = T := bot_sup_eq T

/-- `(R + T) [U, V] = [R U, T V]`, `R + T` the sum map `[R i', T j']`. -/
theorem sumMap_junc {i' : X' ⟶ S'} {j' : Y' ⟶ S'} (h : IsCoproduct i' j') (R : X ⟶ X') (T : Y ⟶ Y') (U : X' ⟶ Z)
    (V : Y' ⟶ Z) : junc i j (R ≫ i') (T ≫ j') ≫ junc i' j' U V = junc i j (R ≫ U) (T ≫ V) :=
  calc junc i j (R ≫ i') (T ≫ j') ≫ junc i' j' U V
        = junc i j ((R ≫ i') ≫ junc i' j' U V) ((T ≫ j') ≫ junc i' j' U V) := junc_comp _ _ _
    _ = junc i j (R ≫ i' ≫ junc i' j' U V) (T ≫ j' ≫ junc i' j' U V) :=
      congrArg₂ (junc i j) (Category.assoc _ _ _) (Category.assoc _ _ _)
    _ = junc i j (R ≫ U) (T ≫ V) := congrArg₂ (junc i j) (whisker_eq R (inl_junc h U V)) (whisker_eq T (inr_junc h U V))

/-- `[R, T]° = R° i ⊔ T° j`. -/
theorem junc_recip (R : X ⟶ Z) (T : Y ⟶ Z) : (junc i j R T)° = R° ≫ i ⊔ T° ≫ j :=
  calc (junc i j R T)° = (i° ≫ R ⊔ j° ≫ T)° := rfl
    _ = (i° ≫ R)° ⊔ (j° ≫ T)° := recip_sup _ _
    _ = R° ≫ i°° ⊔ T° ≫ j°° := le_antisymm (sup_le_sup (le_of_eq (recip_comp _ _)) (le_of_eq (recip_comp _ _))) (sup_le_sup (ge_of_eq (recip_comp _ _)) (ge_of_eq (recip_comp _ _)))
    _ = R° ≫ i ⊔ T° ≫ j := le_antisymm (sup_le_sup (le_of_eq (whisker_eq R° (recip_recip i))) (le_of_eq (whisker_eq T° (recip_recip j)))) (sup_le_sup (ge_of_eq (whisker_eq R° (recip_recip i))) (ge_of_eq (whisker_eq T° (recip_recip j))))

/-- `(R + T)° = R° + T°`. -/
theorem junc_sumMap_recip {i' : X' ⟶ S'} {j' : Y' ⟶ S'} (R : X ⟶ X') (T : Y ⟶ Y') :
    (junc i j (R ≫ i') (T ≫ j'))° = junc i' j' (R° ≫ i) (T° ≫ j) :=
  calc (junc i j (R ≫ i') (T ≫ j'))° = (R ≫ i')° ≫ i ⊔ (T ≫ j')° ≫ j := junc_recip _ _
    _ = (i'° ≫ R°) ≫ i ⊔ (j'° ≫ T°) ≫ j := le_antisymm (sup_le_sup (le_of_eq (eq_whisker (recip_comp _ _) i)) (le_of_eq (eq_whisker (recip_comp _ _) j))) (sup_le_sup (ge_of_eq (eq_whisker (recip_comp _ _) i)) (ge_of_eq (eq_whisker (recip_comp _ _) j)))
    _ = i'° ≫ R° ≫ i ⊔ j'° ≫ T° ≫ j := le_antisymm (sup_le_sup (le_of_eq (Category.assoc _ _ _)) (le_of_eq (Category.assoc _ _ _))) (sup_le_sup (ge_of_eq (Category.assoc _ _ _)) (ge_of_eq (Category.assoc _ _ _)))
    _ = junc i' j' (R° ≫ i) (T° ≫ j) := rfl

/-- `[T, R]` over `(j, i)` is `[R, T]` over `(i, j)`: `⊔` commutes, so naming the summands the other way round
    changes nothing (freyd `thin_est_junc_swap`). -/
theorem junc_swap (R : X ⟶ Z) (T : Y ⟶ Z) : junc j i T R = junc i j R T :=
  calc junc j i T R = j° ≫ T ⊔ i° ≫ R := rfl
    _ = i° ≫ R ⊔ j° ≫ T := sup_comm _ _
    _ = junc i j R T := rfl

/-- A relation below `[V₁, V₂]° K` splits by the ranges of `V₁` and `V₂`: `U = dom V₁° U ⊔ dom V₂° U`
    (freyd `est_ran_split`, `thin_est_ran_split`); `[V₁, V₂]° = V₁° i ⊔ V₂° j`, and `i`, `j` are entire. -/
theorem eq_dom_comp_junc_of_le (h : IsCoproduct i j) {V₁ : X ⟶ Z} {V₂ : Y ⟶ Z} {K : S ⟶ W} {U : Z ⟶ W}
    (hU : U ≤ (junc i j V₁ V₂)° ≫ K) : U = dom V₁° ≫ U ⊔ dom V₂° ≫ U :=
  calc U = dom (V₁° ≫ i) ≫ U ⊔ dom (V₂° ≫ j) ≫ U :=
        eq_dom_comp_sup_of_le (le_trans hU (le_of_eq (eq_whisker (junc_recip V₁ V₂) K)))
    -- `i`, `j` are entire: `dom i = 𝟙 ⊓ i i° = 𝟙`
    _ = dom V₁° ≫ U ⊔ dom V₂° ≫ U := le_antisymm (sup_le_sup (le_of_eq (eq_whisker (dom_comp_entire V₁° (inf_of_le_left (le_of_eq (Eq.symm h.inl_recip)))) U)) (le_of_eq (eq_whisker (dom_comp_entire V₂° (inf_of_le_left (le_of_eq (Eq.symm h.inr_recip)))) U))) (sup_le_sup (ge_of_eq (eq_whisker (dom_comp_entire V₁° (inf_of_le_left (le_of_eq (Eq.symm h.inl_recip)))) U)) (ge_of_eq (eq_whisker (dom_comp_entire V₂° (inf_of_le_left (le_of_eq (Eq.symm h.inr_recip)))) U)))

/-- `[R, T]` is monotone in both arguments. -/
theorem junc_mono {R R' : X ⟶ Z} {T T' : Y ⟶ Z} (hR : R ≤ R') (hT : T ≤ T') : junc i j R T ≤ junc i j R' T' :=
  calc junc i j R T = i° ≫ R ⊔ j° ≫ T := rfl
    _ ≤ i° ≫ R' ⊔ j° ≫ T' := sup_le_sup (comp_mono le_rfl hR) (comp_mono le_rfl hT)
    _ = junc i j R' T' := rfl

/-- `[R ⊔ R', T ⊔ T'] = [R, T] ⊔ [R', T']`. -/
theorem junc_sup (R R' : X ⟶ Z) (T T' : Y ⟶ Z) : junc i j (R ⊔ R') (T ⊔ T') = junc i j R T ⊔ junc i j R' T' :=
  calc junc i j (R ⊔ R') (T ⊔ T') = i° ≫ (R ⊔ R') ⊔ j° ≫ (T ⊔ T') := rfl
    _ = (i° ≫ R ⊔ i° ≫ R') ⊔ (j° ≫ T ⊔ j° ≫ T') := le_antisymm (sup_le_sup (le_of_eq (comp_sup _ _ _)) (le_of_eq (comp_sup _ _ _))) (sup_le_sup (ge_of_eq (comp_sup _ _ _)) (ge_of_eq (comp_sup _ _ _)))
    _ = (i° ≫ R ⊔ j° ≫ T) ⊔ (i° ≫ R' ⊔ j° ≫ T') := sup_sup_sup_comm _ _ _ _
    _ = junc i j R T ⊔ junc i j R' T' := rfl

/-- **B&dM 5.9**, reflection fused: `[i T, j T] = T`, a relation out of `S` is the junction of its two arms. -/
theorem junc_eta (h : IsCoproduct i j) (T : S ⟶ Z) : junc i j (i ≫ T) (j ≫ T) = T :=
  calc junc i j (i ≫ T) (j ≫ T) = junc i j i j ≫ T := Eq.symm (junc_comp i j T)
    _ = 𝟙 S ≫ T := eq_whisker h.cover T
    _ = T := Category.id_comp T

/-- `[A, B] ⊓ [A', B'] = [A ⊓ A', B ⊓ B']`: `≥` is `junc_mono`; `≤` reads the meet back through `junc_eta`, and
    `i`, `j` pick each arm of both junctions (`inl_junc`, `inr_junc`). -/
theorem junc_inf (h : IsCoproduct i j) (A A' : X ⟶ Z) (B B' : Y ⟶ Z) :
    junc i j A B ⊓ junc i j A' B' = junc i j (A ⊓ A') (B ⊓ B') :=
  calc junc i j A B ⊓ junc i j A' B' = junc i j (i ≫ (junc i j A B ⊓ junc i j A' B'))
          (j ≫ (junc i j A B ⊓ junc i j A' B')) := Eq.symm (junc_eta h _)
    -- `≤`: `i`, `j` pick each arm of both junctions; `≥`: `junc_mono`, then `junc_eta` back
    _ = junc i j (A ⊓ A') (B ⊓ B') := le_antisymm
      (le_trans (junc_mono (le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right))
          (le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)))
        (le_of_eq (congrArg₂ (junc i j) (le_antisymm (inf_le_inf (le_of_eq (inl_junc h A B)) (le_of_eq (inl_junc h A' B'))) (inf_le_inf (ge_of_eq (inl_junc h A B)) (ge_of_eq (inl_junc h A' B'))))
          (le_antisymm (inf_le_inf (le_of_eq (inr_junc h A B)) (le_of_eq (inr_junc h A' B'))) (inf_le_inf (ge_of_eq (inr_junc h A B)) (ge_of_eq (inr_junc h A' B')))))))
      (le_trans (le_inf (junc_mono inf_le_left inf_le_left) (junc_mono inf_le_right inf_le_right))
        (ge_of_eq (junc_eta h _)))

/-- `R i ⊓ (P i ⊔ Q j) = (R ⊓ P) i`: distribute; by the modular law `R i ⊓ P i ≤ (R ⊓ P i i°) i = (R ⊓ P) i` and
    `R i ⊓ Q j ≤ (R ⊓ Q j i°) i = ⊥`, as `i i° = 𝟙` and `j i° = ⊥`. -/
theorem comp_inl_inf (h : IsCoproduct i j) (R P : W ⟶ X) (Q : W ⟶ Y) : R ≫ i ⊓ (P ≫ i ⊔ Q ≫ j) = (R ⊓ P) ≫ i :=
  calc R ≫ i ⊓ (P ≫ i ⊔ Q ≫ j) = R ≫ i ⊓ P ≫ i ⊔ R ≫ i ⊓ Q ≫ j := inf_sup_left _ _ _
    -- the modular law at `R`, `i`: `P i i° = P` and `Q j i° = ⊥`
    _ = (R ⊓ P) ≫ i ⊔ ⊥ := le_antisymm (sup_le_sup (le_of_eq (le_antisymm (le_trans (modular R i (P ≫ i)) (le_of_eq (eq_whisker (le_antisymm (inf_le_inf_left R (le_of_eq (Eq.trans (Category.assoc P i i°) (Eq.trans (whisker_eq P h.inl_recip) (Category.comp_id P))))) (inf_le_inf_left R (ge_of_eq (Eq.trans (Category.assoc P i i°) (Eq.trans (whisker_eq P h.inl_recip) (Category.comp_id P)))))) i)))
        (le_inf (comp_mono inf_le_left le_rfl) (comp_mono inf_le_right le_rfl)))) (le_of_eq (bot_unique (le_trans (modular R i (Q ≫ j)) (le_of_eq (Eq.trans (eq_whisker (Eq.trans (le_antisymm (inf_le_inf_left R (le_of_eq (Eq.trans (Category.assoc Q j i°) (Eq.trans (whisker_eq Q h.inr_inl) (comp_bot Q))))) (inf_le_inf_left R (ge_of_eq (Eq.trans (Category.assoc Q j i°) (Eq.trans (whisker_eq Q h.inr_inl) (comp_bot Q)))))) (inf_bot_eq R)) i)
        (bot_comp i))))))) (sup_le_sup (ge_of_eq (le_antisymm (le_trans (modular R i (P ≫ i)) (le_of_eq (eq_whisker (le_antisymm (inf_le_inf_left R (le_of_eq (Eq.trans (Category.assoc P i i°) (Eq.trans (whisker_eq P h.inl_recip) (Category.comp_id P))))) (inf_le_inf_left R (ge_of_eq (Eq.trans (Category.assoc P i i°) (Eq.trans (whisker_eq P h.inl_recip) (Category.comp_id P)))))) i)))
        (le_inf (comp_mono inf_le_left le_rfl) (comp_mono inf_le_right le_rfl)))) (ge_of_eq (bot_unique (le_trans (modular R i (Q ≫ j)) (le_of_eq (Eq.trans (eq_whisker (Eq.trans (le_antisymm (inf_le_inf_left R (le_of_eq (Eq.trans (Category.assoc Q j i°) (Eq.trans (whisker_eq Q h.inr_inl) (comp_bot Q))))) (inf_le_inf_left R (ge_of_eq (Eq.trans (Category.assoc Q j i°) (Eq.trans (whisker_eq Q h.inr_inl) (comp_bot Q)))))) (inf_bot_eq R)) i)
        (bot_comp i)))))))
    _ = (R ⊓ P) ≫ i := sup_bot_eq _

/-- `(R + T) ⊓ [P, Q] [U, V]° = (R ⊓ P U°) + (T ⊓ Q V°)`, `+` the sum map `[R i', T j']`: `junc_comp`,
    `junc_inf`, then each arm by `comp_inl_inf` (at `(j', i')` for the right arm). -/
theorem sumMap_inf_junc_recip {i' : X' ⟶ S'} {j' : Y' ⟶ S'} (h : IsCoproduct i j) (h' : IsCoproduct i' j')
    (R : X ⟶ X') (T : Y ⟶ Y') (P : X ⟶ Z) (Q : Y ⟶ Z) (U : X' ⟶ Z) (V : Y' ⟶ Z) :
    junc i j (R ≫ i') (T ≫ j') ⊓ (junc i j P Q ≫ (junc i' j' U V)°) =
      junc i j ((R ⊓ P ≫ U°) ≫ i') ((T ⊓ Q ≫ V°) ≫ j') :=
  calc junc i j (R ≫ i') (T ≫ j') ⊓ (junc i j P Q ≫ (junc i' j' U V)°)
        = junc i j (R ≫ i') (T ≫ j') ⊓ junc i j (P ≫ (junc i' j' U V)°) (Q ≫ (junc i' j' U V)°) :=
          le_antisymm (inf_le_inf_left _ (le_of_eq (junc_comp _ _ _))) (inf_le_inf_left _ (ge_of_eq (junc_comp _ _ _)))
    _ = junc i j (R ≫ i' ⊓ P ≫ (junc i' j' U V)°) (T ≫ j' ⊓ Q ≫ (junc i' j' U V)°) := junc_inf h _ _ _ _
    _ = junc i j (R ≫ i' ⊓ P ≫ (U° ≫ i' ⊔ V° ≫ j')) (T ≫ j' ⊓ Q ≫ (U° ≫ i' ⊔ V° ≫ j')) := congrArg₂ (junc i j)
      (le_antisymm (inf_le_inf_left _ (le_of_eq (whisker_eq P (junc_recip U V)))) (inf_le_inf_left _ (ge_of_eq (whisker_eq P (junc_recip U V))))) (le_antisymm (inf_le_inf_left _ (le_of_eq (whisker_eq Q (junc_recip U V)))) (inf_le_inf_left _ (ge_of_eq (whisker_eq Q (junc_recip U V)))))
    _ = junc i j (R ≫ i' ⊓ ((P ≫ U°) ≫ i' ⊔ (P ≫ V°) ≫ j')) (T ≫ j' ⊓ ((Q ≫ V°) ≫ j' ⊔ (Q ≫ U°) ≫ i')) :=
      congrArg₂ (junc i j)
        (le_antisymm (inf_le_inf_left _ (le_of_eq (Eq.trans (comp_sup _ _ _)
          (le_antisymm (sup_le_sup (le_of_eq (Eq.symm (Category.assoc _ _ _))) (le_of_eq (Eq.symm (Category.assoc _ _ _)))) (sup_le_sup (ge_of_eq (Eq.symm (Category.assoc _ _ _))) (ge_of_eq (Eq.symm (Category.assoc _ _ _)))))))) (inf_le_inf_left _ (ge_of_eq (Eq.trans (comp_sup _ _ _)
          (le_antisymm (sup_le_sup (le_of_eq (Eq.symm (Category.assoc _ _ _))) (le_of_eq (Eq.symm (Category.assoc _ _ _)))) (sup_le_sup (ge_of_eq (Eq.symm (Category.assoc _ _ _))) (ge_of_eq (Eq.symm (Category.assoc _ _ _)))))))))
        (le_antisymm (inf_le_inf_left _ (le_of_eq (Eq.trans (comp_sup _ _ _) (Eq.trans (sup_comm _ _)
          (le_antisymm (sup_le_sup (le_of_eq (Eq.symm (Category.assoc _ _ _))) (le_of_eq (Eq.symm (Category.assoc _ _ _)))) (sup_le_sup (ge_of_eq (Eq.symm (Category.assoc _ _ _))) (ge_of_eq (Eq.symm (Category.assoc _ _ _))))))))) (inf_le_inf_left _ (ge_of_eq (Eq.trans (comp_sup _ _ _) (Eq.trans (sup_comm _ _)
          (le_antisymm (sup_le_sup (le_of_eq (Eq.symm (Category.assoc _ _ _))) (le_of_eq (Eq.symm (Category.assoc _ _ _)))) (sup_le_sup (ge_of_eq (Eq.symm (Category.assoc _ _ _))) (ge_of_eq (Eq.symm (Category.assoc _ _ _))))))))))
    _ = junc i j ((R ⊓ P ≫ U°) ≫ i') ((T ⊓ Q ≫ V°) ≫ j') :=
      congrArg₂ (junc i j) (comp_inl_inf h' _ _ _) (comp_inl_inf h'.swap _ _ _)

/-- **B&dM 5.9**, the universal property: `[R, T] = [R', T'] ↔ R = R' ∧ T = T'`, `i`, `j` read the arms back. -/
theorem junc_inj (h : IsCoproduct i j) {R R' : X ⟶ Z} {T T' : Y ⟶ Z} :
    junc i j R T = junc i j R' T' ↔ R = R' ∧ T = T' :=
  ⟨fun e => ⟨(inl_junc h R T).symm.trans ((congrArg (i ≫ ·) e).trans (inl_junc h R' T')),
    (inr_junc h R T).symm.trans ((congrArg (j ≫ ·) e).trans (inr_junc h R' T'))⟩, fun ⟨e₁, e₂⟩ => e₁ ▸ e₂ ▸ rfl⟩

end DistributiveAllegory

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [DivisionAllegory C] {V X Y Z : C}

-- the divisions' one spelling, as on `Core.Rel` (`Rel/Core/Div.lean`); in scope beside `Allegory`'s `°`
scoped infixl:70 " / " => DivisionAllegory.rdiv
@[inherit_doc DivisionAllegory.ldiv] scoped infix:70 (priority := high) " \\ " => DivisionAllegory.ldiv

/-- Right adjoints compose: `R / (S₁ S₂) = (R / S₂) / S₁`. -/
theorem rdiv_comp (R : V ⟶ Z) (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) : R / S₁ ≫ S₂ = R / S₂ / S₁ :=
  -- each side's counit, through `(· S₁) ⊣ (· / S₁)` and `(· S₂) ⊣ (· / S₂)`, puts it below the other
  calc R / S₁ ≫ S₂ = R / S₁ ≫ S₂ ⊓ R / S₂ / S₁ := Eq.symm (inf_of_le_left
        (GaloisConnection.le_u (galois_rdiv S₁) (GaloisConnection.le_u (galois_rdiv S₂)
          (le_trans (le_of_eq (Category.assoc _ _ _)) (GaloisConnection.l_u_le (galois_rdiv (S₁ ≫ S₂)) R)))))
    _ = R / S₂ / S₁ := inf_of_le_right (GaloisConnection.le_u (galois_rdiv (S₁ ≫ S₂))
      (le_trans (ge_of_eq (Category.assoc _ _ _)) (le_trans (Allegory.comp_mono (GaloisConnection.l_u_le (galois_rdiv S₁) _) le_rfl)
        (GaloisConnection.l_u_le (galois_rdiv S₂) R))))

/-- `R (A / m) ≤ (R A) / m`: by `(· m) ⊣ (· / m)`, as `R (A / m) m ≤ R A` is the counit under `R`. -/
theorem comp_rdiv_le (R : V ⟶ X) (A : X ⟶ Z) (m : Y ⟶ Z) : R ≫ (A / m) ≤ R ≫ A / m :=
  calc R ≫ (A / m) ≤ (R ≫ (A / m)) ≫ m / m := GaloisConnection.le_u_l (galois_rdiv m) _
    _ ≤ R ≫ (A / m) ≫ m / m := GaloisConnection.monotone_u (galois_rdiv m) (le_of_eq (Category.assoc _ _ _))
    _ ≤ R ≫ A / m := GaloisConnection.monotone_u (galois_rdiv m)
      (Allegory.comp_mono le_rfl (GaloisConnection.l_u_le (galois_rdiv m) A))

/-- `T m ≤ m ⟹ (A / m) T ≤ A / m`: by `(· m) ⊣ (· / m)`, as `(A / m) T m ≤ (A / m) m ≤ A`. -/
theorem rdiv_comp_le {A : V ⟶ Z} {m : Y ⟶ Z} {T : Y ⟶ Y} (h : T ≫ m ≤ m) : (A / m) ≫ T ≤ A / m :=
  calc (A / m) ≫ T ≤ ((A / m) ≫ T) ≫ m / m := GaloisConnection.le_u_l (galois_rdiv m) _
    _ ≤ (A / m) ≫ T ≫ m / m := GaloisConnection.monotone_u (galois_rdiv m) (le_of_eq (Category.assoc _ _ _))
    _ ≤ (A / m) ≫ m / m := GaloisConnection.monotone_u (galois_rdiv m) (Allegory.comp_mono le_rfl h)
    _ ≤ A / m := GaloisConnection.monotone_u (galois_rdiv m) (GaloisConnection.l_u_le (galois_rdiv m) A)

/-- `(S₁ S₂) \ R = S₂ \ (S₁ \ R)`. -/
theorem ldiv_comp (S₁ : V ⟶ X) (S₂ : X ⟶ Y) (R : V ⟶ Z) : S₁ ≫ S₂ \ R = (S₂) \ (S₁ \ R) :=
  -- each side's counit, through `(S₁ ·) ⊣ (S₁ \ ·)` and `(S₂ ·) ⊣ (S₂ \ ·)`, puts it below the other
  calc S₁ ≫ S₂ \ R = S₁ ≫ S₂ \ R ⊓ (S₂) \ (S₁ \ R) := Eq.symm (inf_of_le_left
        (GaloisConnection.le_u (galois_ldiv S₂) (GaloisConnection.le_u (galois_ldiv S₁)
          (le_trans (ge_of_eq (Category.assoc _ _ _)) (GaloisConnection.l_u_le (galois_ldiv (S₁ ≫ S₂)) R)))))
    _ = (S₂) \ (S₁ \ R) := inf_of_le_right (GaloisConnection.le_u (galois_ldiv (S₁ ≫ S₂))
      (le_trans (le_of_eq (Category.assoc _ _ _)) (le_trans (Allegory.comp_mono le_rfl (GaloisConnection.l_u_le (galois_ldiv S₂) _))
        (GaloisConnection.l_u_le (galois_ldiv S₁) R))))

/-- `R / (S ⊔ T) = R / S ⊓ R / T`: `R / ·` turns joins into meets;
    `U (S ⊔ T) = U S ⊔ U T` is `galois_ldiv`'s `l_sup`. -/
theorem rdiv_sup {C : Type u} [Category.{v} C] [∀ X Y : C, Lattice (X ⟶ Y)] [DivisionAllegory C] {X Y Z : C}
    (R : X ⟶ Z) (S T : Y ⟶ Z) : R / (S ⊔ T) = R / S ⊓ R / T :=
  -- `≤`: `S ≤ S ⊔ T` under the counit; `≥`: `(R / S ⊓ R / T) ≫ ·` keeps `⊔`, a left adjoint
  calc R / (S ⊔ T) = R / (S ⊔ T) ⊓ (R / S ⊓ R / T) := Eq.symm (inf_of_le_left (le_inf
        (GaloisConnection.le_u (galois_rdiv S)
          (le_trans (Allegory.comp_mono le_rfl le_sup_left) (GaloisConnection.l_u_le (galois_rdiv (S ⊔ T)) R)))
        (GaloisConnection.le_u (galois_rdiv T)
          (le_trans (Allegory.comp_mono le_rfl le_sup_right) (GaloisConnection.l_u_le (galois_rdiv (S ⊔ T)) R)))))
    _ = R / S ⊓ R / T := inf_of_le_right (GaloisConnection.le_u (galois_rdiv (S ⊔ T))
      (le_trans (le_of_eq (GaloisConnection.l_sup (galois_ldiv _)))
        (sup_le (le_trans (Allegory.comp_mono inf_le_left le_rfl) (GaloisConnection.l_u_le (galois_rdiv S) R))
          (le_trans (Allegory.comp_mono inf_le_right le_rfl) (GaloisConnection.l_u_le (galois_rdiv T) R)))))

end DivisionAllegory

namespace Allegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [Allegory C] {X Y Z : C}

/-- A simple `f` (`f° f ≤ 𝟙`) distributes over meets on its right (Freyd §2.13): `≥` is `modular'` at `f`, `R`,
    `f T`, then `f° f ≤ 𝟙`. -/
theorem simple_comp_inf {f : X ⟶ Y} (hS : f° ≫ f ≤ 𝟙 Y) (R T : Y ⟶ Z) : f ≫ (R ⊓ T) = f ≫ R ⊓ f ≫ T :=
  le_antisymm (le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right))
    (calc f ≫ R ⊓ f ≫ T ≤ f ≫ (R ⊓ (f° ≫ f ≫ T)) := modular' _ _ _
      _ ≤ f ≫ (R ⊓ (𝟙 Y ≫ T)) :=
        comp_mono le_rfl (inf_le_inf_left _ (by rw [← Category.assoc]; exact comp_mono hS le_rfl))
      _ = f ≫ (R ⊓ T) := by rw [Category.id_comp])

/-- A simple `f` cancels a meet on the left: `(R ⊓ T f°) f = R f ⊓ T`; `≤` is `f° f ≤ 𝟙`, `≥` the modular law. -/
theorem inf_comp_simple {f : Y ⟶ Z} (hS : f° ≫ f ≤ 𝟙 Z) (R : X ⟶ Y) (T : X ⟶ Z) : (R ⊓ T ≫ f°) ≫ f = R ≫ f ⊓ T :=
  le_antisymm
    (le_inf (comp_mono inf_le_left le_rfl)
      (calc (R ⊓ T ≫ f°) ≫ f ≤ (T ≫ f°) ≫ f := comp_mono inf_le_right le_rfl
        _ = T ≫ f° ≫ f := Category.assoc _ _ _
        _ ≤ T ≫ 𝟙 Z := comp_mono le_rfl hS
        _ = T := Category.comp_id _))
    (modular _ _ _)

/-- `(· f) ⊣ (· f°)` for a map `f` (table 0.1a row `·f ⊣ ·f°`): the unit is `𝟙 ≤ f f°` (entire), the counit
    `f° f ≤ 𝟙` (simple); their cells are `GaloisConnection.le_u_l`, `l_u_le`, `l_sup`, `u_inf`. -/
theorem galois_comp_map {f : Y ⟶ Z} (hE : 𝟙 Y ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Z) :
    GaloisConnection (fun T : X ⟶ Y => T ≫ f) (· ≫ f°) := fun T R =>
  ⟨fun h => calc T = T ≫ 𝟙 Y := (Category.comp_id _).symm
        _ ≤ T ≫ f ≫ f° := comp_mono le_rfl hE
        _ = (T ≫ f) ≫ f° := (Category.assoc _ _ _).symm
        _ ≤ R ≫ f° := comp_mono h le_rfl,
   fun h => calc T ≫ f ≤ (R ≫ f°) ≫ f := comp_mono h le_rfl
        _ = R ≫ f° ≫ f := Category.assoc _ _ _
        _ ≤ R ≫ 𝟙 Z := comp_mono le_rfl hS
        _ = R := Category.comp_id _⟩

/-- `(f° ·) ⊣ (f ·)` for a map `f` (row `f° · ⊣ f ·`), the same entire/simple unit and counit. -/
theorem galois_map_comp {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Y) :
    GaloisConnection (fun T : X ⟶ Z => f° ≫ T) (f ≫ ·) := fun T R =>
  ⟨fun h => calc T = 𝟙 X ≫ T := (Category.id_comp _).symm
        _ ≤ (f ≫ f°) ≫ T := comp_mono hE le_rfl
        _ = f ≫ f° ≫ T := Category.assoc _ _ _
        _ ≤ f ≫ R := comp_mono le_rfl h,
   fun h => calc f° ≫ T ≤ f° ≫ f ≫ R := comp_mono le_rfl h
        _ = (f° ≫ f) ≫ R := (Category.assoc _ _ _).symm
        _ ≤ 𝟙 Y ≫ R := comp_mono hS le_rfl
        _ = R := Category.id_comp _⟩

end Allegory

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [DivisionAllegory C] {X Y Z : C}
open Allegory

/-- Dividing by a map `f` (entire `𝟙 ≤ f f°`, simple `f° f ≤ 𝟙`) is composing with `f°`: `R / f = R f°`; `≤` is
    `R / f ≤ (R / f) f f°` (entire) and the counit, `≥` is `R f° f ≤ R` (simple) through `(· f) ⊣ (· / f)`. -/
theorem rdiv_map {f : Y ⟶ Z} (hE : 𝟙 Y ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Z) (R : X ⟶ Z) : R / f = R ≫ f° :=
  calc R / f = R / f ⊓ R ≫ f° := Eq.symm (inf_of_le_left (le_trans (ge_of_eq (Category.comp_id (R / f)))
        (le_trans (comp_mono le_rfl hE) (le_trans (ge_of_eq (Category.assoc _ _ _))
          (comp_mono (GaloisConnection.l_u_le (galois_rdiv f) R) le_rfl)))))
    _ = R ≫ f° := inf_of_le_right (GaloisConnection.le_u (galois_rdiv f)
      (le_trans (le_of_eq (Category.assoc _ _ _)) (le_trans (comp_mono le_rfl hS) (le_of_eq (Category.comp_id R)))))

/-- `R° L ≤ S°` for any `L ≤ (S / R)°`: the converse of the counit `(S / R) R ≤ S`. The right halves of `Λ` and of
    `est` are its instances, so their laws hold for any relation below them (a partial `Λ` on arrays as well). -/
theorem recip_comp_le_recip {W : C} {R : X ⟶ Y} {S : W ⟶ Y} {L : X ⟶ W} (h : L ≤ (S / R)°) : R° ≫ L ≤ S° :=
  calc R° ≫ L ≤ R° ≫ (S / R)° := comp_mono le_rfl h
    _ = ((S / R) ≫ R)° := Eq.symm (recip_comp _ _)
    _ ≤ S° := recip_mono (GaloisConnection.l_u_le (galois_rdiv R) _)

/-- **thin-defn** (companion 08-thinning, p.80): `thin(E, Q) = (E / E) ⊓ (E° \ (Q° E°))`, the `E`-subsets each of whose
    dropped members is `Q`-below a kept one. `E` is any membership relation, so the set model's `∋` and the list
    model's `∋` both instantiate it. -/
def thin (E : Y ⟶ X) (Q : X ⟶ X) : Y ⟶ Y := E / E ⊓ E° \ Q° ≫ E°

/-- **thin-laws** row 2 (p.80): `thin(Q) E ≤ E`, thinning only shrinks, by the counit of `(· E) ⊣ (· / E)`. -/
theorem thin_comp_le (E : Y ⟶ X) (Q : X ⟶ X) : thin E Q ≫ E ≤ E :=
  calc thin E Q ≫ E ≤ (E / E) ≫ E := comp_mono inf_le_left le_rfl
    _ ≤ E := GaloisConnection.l_u_le (galois_rdiv E) E

/-- **thin-laws** row 3 (p.80): `E° thin(Q) ≤ Q° E°`, by the counit of `(E° ·) ⊣ (E° \ ·)`. -/
theorem recip_comp_thin_le (E : Y ⟶ X) (Q : X ⟶ X) : E° ≫ thin E Q ≤ Q° ≫ E° :=
  calc E° ≫ thin E Q ≤ E° ≫ (E° \ Q° ≫ E°) := comp_mono le_rfl inf_le_right
    _ ≤ Q° ≫ E° := GaloisConnection.l_u_le (galois_ldiv E°) _

/-- **thin-laws** row 4 (p.80): `thin` is monotone in `Q`, `E° \ ·` being a right adjoint. -/
theorem thin_mono (E : Y ⟶ X) {Q R : X ⟶ X} (h : Q ≤ R) : thin E Q ≤ thin E R :=
  calc thin E Q = E / E ⊓ E° \ Q° ≫ E° := rfl
    _ ≤ E / E ⊓ E° \ R° ≫ E° :=
      inf_le_inf_left _ (GaloisConnection.monotone_u (galois_ldiv E°) (comp_mono (recip_mono h) le_rfl))
    _ = thin E R := rfl

/-- **thin-laws** row 5 (p.80): a reflexive `Q` keeps the whole subset, by the units of both adjunctions. -/
theorem id_le_thin (E : Y ⟶ X) {Q : X ⟶ X} (h : 𝟙 X ≤ Q) : 𝟙 Y ≤ thin E Q :=
  calc 𝟙 Y ≤ 𝟙 Y ≫ E / E ⊓ E° \ E° ≫ 𝟙 Y :=
        le_inf (GaloisConnection.le_u_l (galois_rdiv E) _) (GaloisConnection.le_u_l (galois_ldiv E°) _)
    _ = E / E ⊓ E° \ E° := le_antisymm (inf_le_inf (le_of_eq (congrArg₂ rdiv (Category.id_comp E) rfl)) (le_of_eq (congrArg (ldiv E°) (Category.comp_id E°)))) (inf_le_inf (ge_of_eq (congrArg₂ rdiv (Category.id_comp E) rfl)) (ge_of_eq (congrArg (ldiv E°) (Category.comp_id E°))))
    _ = E / E ⊓ E° \ (𝟙 X)° ≫ E° := le_antisymm (inf_le_inf_left (E / E) (le_of_eq (congrArg (ldiv E°) (Eq.trans (Eq.symm (Category.id_comp E°)) (eq_whisker (Eq.symm recip_id) E°))))) (inf_le_inf_left (E / E) (ge_of_eq (congrArg (ldiv E°) (Eq.trans (Eq.symm (Category.id_comp E°)) (eq_whisker (Eq.symm recip_id) E°)))))
    _ ≤ thin E Q := inf_le_inf_left _ (GaloisConnection.monotone_u (galois_ldiv E°) (comp_mono (recip_mono h) le_rfl))

end DivisionAllegory

/-! ### Inductive relations (B&dM §6.4, pp.146–147): `R` is inductive when `Z / R ≤ Z` forces `Z = ⊤` -/

namespace Allegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [∀ X Y : C, OrderTop (X ⟶ Y)] [Allegory C]
  {X Y : C}

/-- `⊤° = ⊤`: `°` is an order isomorphism. -/
theorem recip_top : (⊤ : X ⟶ Y)° = ⊤ := le_antisymm le_top (le_recip_iff.2 le_top)

/-- `W ≤ ⊤ (𝟙 ⊓ ⊤ W)`: `W` factors through the coreflexive of the points it reaches (companion (6.5d), p.149); the
    modular law at `⊤`, `𝟙`, `W`. -/
theorem le_top_ran (W : X ⟶ Y) : W ≤ (⊤ : X ⟶ Y) ≫ (𝟙 Y ⊓ (⊤ : Y ⟶ X) ≫ W) :=
  calc W = ((⊤ : X ⟶ Y) ≫ 𝟙 Y) ⊓ W := by rw [Category.comp_id, top_inf_eq]
    _ ≤ (⊤ : X ⟶ Y) ≫ (𝟙 Y ⊓ (⊤ : X ⟶ Y)° ≫ W) := modular' _ _ _
    _ = (⊤ : X ⟶ Y) ≫ (𝟙 Y ⊓ (⊤ : Y ⟶ X) ≫ W) := by rw [recip_top]

/-- A coreflexive `Q` with `⊤ ≤ ⊤ Q` is `𝟙` (companion (6.5d), p.149): the modular law, then `Q° = Q`, `Q Q = Q`. -/
theorem id_le_of_top_le {Q : Y ⟶ Y} (hQ : Q ≤ 𝟙 Y) (h : (⊤ : Y ⟶ Y) ≤ ⊤ ≫ Q) : 𝟙 Y ≤ Q :=
  calc 𝟙 Y ≤ ((⊤ : Y ⟶ Y) ≫ Q) ⊓ 𝟙 Y := le_inf (le_top.trans h) le_rfl
    _ ≤ ((⊤ : Y ⟶ Y) ⊓ 𝟙 Y ≫ Q°) ≫ Q := modular _ _ _
    _ ≤ (𝟙 Y ≫ Q) ≫ Q := comp_mono (inf_le_right.trans (by rw [corefl_recip hQ])) le_rfl
    _ = Q := by rw [Category.id_comp, corefl_comp_self hQ]

/-- A coreflexive `Q` is the part below `𝟙` of `Q ⊤`: `Q ≤ 𝟙 ⟹ 𝟙 ⊓ Q ⊤ = Q`; `≤` is the modular law and `Q° = Q`
    below `𝟙`, `≥` is `Q = Q 𝟙 ≤ Q ⊤`. -/
theorem id_inf_corefl_top {Q : Y ⟶ Y} (hQ : Q ≤ 𝟙 Y) : 𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y) = Q :=
  le_antisymm
    (calc 𝟙 Y ⊓ Q ≫ (⊤ : Y ⟶ Y) = (Q ≫ ⊤) ⊓ 𝟙 Y := inf_comm _ _
      _ ≤ Q ≫ ((⊤ : Y ⟶ Y) ⊓ Q° ≫ 𝟙 Y) := modular' _ _ _
      _ ≤ Q ≫ (𝟙 Y ≫ 𝟙 Y) := comp_mono le_rfl (inf_le_right.trans (comp_mono ((recip_mono hQ).trans recip_id.le) le_rfl))
      _ = Q := by rw [Category.id_comp, Category.comp_id])
    (le_inf hQ
      (calc Q = Q ≫ 𝟙 Y := (Category.comp_id _).symm
        _ ≤ Q ≫ ⊤ := comp_mono le_rfl le_top))

/-- A **unit** (Freyd §2.15; the terminal object of the maps): `⊤ : U ⟶ U` is below `𝟙`, so every
    `⊤ : X ⟶ U` is simple, and `⊤ : X ⟶ U` is entire, so it is the one map `X ⟶ U`. -/
structure UnitObj (U : C) : Prop where
  top_le_id : (⊤ : U ⟶ U) ≤ 𝟙 U
  top_entire (X : C) : dom (⊤ : X ⟶ U) = 𝟙 X

/-- Out of the unit `U`, `⊤ ran(e) = e`: `≤` is `⊤ e° ≤ ⊤ ≤ 𝟙`, `≥` the modular law `e = e 𝟙 ⊓ e ≤ e (𝟙 ⊓ e° e)`. -/
theorem top_comp_ran {U : C} (hU : UnitObj U) (e : U ⟶ Y) : (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) = e :=
  le_antisymm
    (calc (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) ≤ (⊤ : U ⟶ Y) ≫ e° ≫ e := comp_mono le_rfl inf_le_right
      _ = ((⊤ : U ⟶ Y) ≫ e°) ≫ e := (Category.assoc _ _ _).symm
      _ ≤ 𝟙 U ≫ e := comp_mono (le_top.trans hU.top_le_id) le_rfl
      _ = e := Category.id_comp _)
    (calc e = (e ≫ 𝟙 Y) ⊓ e := by rw [Category.comp_id, inf_idem]
      _ ≤ e ≫ (𝟙 Y ⊓ e° ≫ e) := modular' _ _ _
      _ ≤ (⊤ : U ⟶ Y) ≫ (𝟙 Y ⊓ e° ≫ e) := comp_mono le_top le_rfl)

/-- `R ⊓ S ⊤ = dom S R` (freyd `inter_comp_topMor_eq_dom_comp`): `≤` is the modular law at `𝟙`, then `𝟙 ⊓ S W ≤ S S°`
    by `modular'`; `≥` is `dom S ≤ 𝟙` and `dom S ≤ S S°`. -/
theorem inf_comp_top {A B : C} (R : X ⟶ A) (S : X ⟶ B) : R ⊓ S ≫ (⊤ : B ⟶ A) = dom S ≫ R :=
  le_antisymm
    (calc R ⊓ S ≫ ⊤ = (𝟙 X ≫ R) ⊓ S ≫ ⊤ := by rw [Category.id_comp]
      _ ≤ (𝟙 X ⊓ (S ≫ ⊤) ≫ R°) ≫ R := modular _ _ _
      _ ≤ dom S ≫ R := comp_mono (le_inf inf_le_left
          (calc 𝟙 X ⊓ (S ≫ ⊤) ≫ R° = (S ≫ ⊤ ≫ R°) ⊓ 𝟙 X := by rw [inf_comm, Category.assoc]
            _ ≤ S ≫ ((⊤ ≫ R°) ⊓ S° ≫ 𝟙 X) := modular' _ _ _
            _ ≤ S ≫ S° := comp_mono le_rfl (inf_le_right.trans (Category.comp_id _).le))) le_rfl)
    (le_inf
      (calc dom S ≫ R ≤ 𝟙 X ≫ R := comp_mono inf_le_left le_rfl
        _ = R := Category.id_comp _)
      (calc dom S ≫ R ≤ (S ≫ S°) ≫ R := comp_mono inf_le_right le_rfl
        _ = S ≫ S° ≫ R := Category.assoc ..
        _ ≤ S ≫ ⊤ := comp_mono le_rfl le_top))

/-! #### Products (B&dM 5.1, freyd `AOP/A5_2`): `p : P ⟶ A`, `q : P ⟶ B` tabulating `⊤ : A ⟶ B`; the pair
  `⟨R, S⟩ = R p° ⊓ S q°`, and the product map `R × S` is the pair `⟨p R, q S⟩` into the target's tabulation. -/

/-- The pair `⟨R, S⟩ = R p° ⊓ S q°` into the product tabulated by `p`, `q`. -/
def pair {P A B : C} (p : P ⟶ A) (q : P ⟶ B) (R : X ⟶ A) (S : X ⟶ B) : X ⟶ P := R ≫ p° ⊓ S ≫ q°

variable {P A B P' A' B' M : C} {p : P ⟶ A} {q : P ⟶ B} {p' : P' ⟶ A'} {q' : P' ⟶ B'} {m : M ⟶ A'} {n : M ⟶ B}

omit [∀ X Y : C, OrderTop (X ⟶ Y)] in
/-- `W ⟨R, S⟩ ≤ ⟨W R, W S⟩` (B&dM p.115): composition is lax over `⊓`. -/
theorem comp_pair_le {V : C} (W : V ⟶ X) (R : X ⟶ A) (S : X ⟶ B) : W ≫ pair p q R S ≤ pair p q (W ≫ R) (W ≫ S) :=
  calc W ≫ pair p q R S ≤ W ≫ R ≫ p° ⊓ W ≫ S ≫ q° := le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)
    _ = pair p q (W ≫ R) (W ≫ S) := by simp only [pair, Category.assoc]

omit [∀ X Y : C, OrderTop (X ⟶ Y)] in
/-- B&dM p.116: `⟨R, S⟩° ⟨U, V⟩ ≤ ⟨p R° U, q S° V⟩`; `⟨R, S⟩° ≤ p R°` and `≤ q S°`, then `comp_pair_le`. -/
theorem recip_pair_pair_le (R : X ⟶ A) (S : X ⟶ B) (U : X ⟶ A') (V : X ⟶ B') :
    (pair p q R S)° ≫ pair p' q' U V ≤ pair p' q' (p ≫ R° ≫ U) (q ≫ S° ≫ V) :=
  calc (pair p q R S)° ≫ pair p' q' U V ≤ pair p' q' ((pair p q R S)° ≫ U) ((pair p q R S)° ≫ V) := comp_pair_le _ _ _
    _ ≤ pair p' q' ((R ≫ p°)° ≫ U) ((S ≫ q°)° ≫ V) :=
      inf_le_inf (comp_mono (comp_mono (recip_mono inf_le_left) le_rfl) le_rfl)
        (comp_mono (comp_mono (recip_mono inf_le_right) le_rfl) le_rfl)
    _ = pair p' q' (p ≫ R° ≫ U) (q ≫ S° ≫ V) := by simp only [recip_comp, recip_recip, Category.assoc]


/-- **(5.6)** `⟨R, S⟩ p = dom S R`: `p` simple cancels `p°`, and `q° p = (p° q)° = ⊤`. -/
theorem pair_outl (h : Tabulates p q ⊤) (R : X ⟶ A) (S : X ⟶ B) : pair p q R S ≫ p = dom S ≫ R :=
  calc pair p q R S ≫ p = (S ≫ q° ⊓ R ≫ p°) ≫ p := by rw [pair, inf_comm]
    _ = (S ≫ q°) ≫ p ⊓ R := inf_comp_simple h.f_simple _ _
    _ = R ⊓ S ≫ (p° ≫ q)° := by rw [recip_comp, recip_recip, Category.assoc, inf_comm]
    _ = dom S ≫ R := by rw [h.eq, recip_top, inf_comp_top]

/-- **(5.7)** `⟨R, S⟩ q = dom R S`, as `pair_outl` with `p° q = ⊤`. -/
theorem pair_outr (h : Tabulates p q ⊤) (R : X ⟶ A) (S : X ⟶ B) : pair p q R S ≫ q = dom R ≫ S :=
  calc pair p q R S ≫ q = (R ≫ p°) ≫ q ⊓ S := inf_comp_simple h.g_simple _ _
    _ = S ⊓ R ≫ (p° ≫ q) := by rw [Category.assoc, inf_comm]
    _ = dom R ≫ S := by rw [h.eq, inf_comp_top]

/-- A pair of entire relations is entire: `dom ⟨R, S⟩ = dom (⟨R, S⟩ p) = dom (dom S R) = 𝟙`. -/
theorem pair_entire (h : Tabulates p q ⊤) {R : X ⟶ A} {S : X ⟶ B} (hR : dom R = 𝟙 X) (hS : dom S = 𝟙 X) :
    dom (pair p q R S) = 𝟙 X :=
  calc dom (pair p q R S) = dom (pair p q R S ≫ p) := (dom_comp_entire _ (inf_of_le_left h.f_entire)).symm
    _ = dom (dom S ≫ R) := by rw [pair_outl h]
    _ = 𝟙 X := by rw [hS, Category.id_comp, hR]

/-- A pair of simple relations is simple: `⟨R, S⟩° ⟨R, S⟩ ≤ p R° R p° ⊓ q S° S q° ≤ p p° ⊓ q q° ≤ 𝟙`; with
    `pair_entire`, a pair of maps is a map. -/
theorem pair_simple (h : Tabulates p q ⊤) {R : X ⟶ A} {S : X ⟶ B} (hR : R° ≫ R ≤ 𝟙 A) (hS : S° ≫ S ≤ 𝟙 B) :
    (pair p q R S)° ≫ pair p q R S ≤ 𝟙 P :=
  have key : ∀ {Z : C} {T : X ⟶ Z} {g : P ⟶ Z}, T° ≫ T ≤ 𝟙 Z → (T ≫ g°)° ≫ T ≫ g° ≤ g ≫ g° := fun {Z T g} hT =>
    calc (T ≫ g°)° ≫ T ≫ g° = g ≫ (T° ≫ T) ≫ g° := by simp only [recip_comp, recip_recip, Category.assoc]
      _ ≤ g ≫ 𝟙 Z ≫ g° := comp_mono le_rfl (comp_mono hT le_rfl)
      _ = g ≫ g° := by rw [Category.id_comp]
  calc (pair p q R S)° ≫ pair p q R S ≤ (R ≫ p°)° ≫ R ≫ p° ⊓ (S ≫ q°)° ≫ S ≫ q° :=
        le_inf (comp_mono (recip_mono inf_le_left) inf_le_left) (comp_mono (recip_mono inf_le_right) inf_le_right)
    _ ≤ p ≫ p° ⊓ q ≫ q° := inf_le_inf (key hR) (key hS)
    _ ≤ 𝟙 P := h.joint

/-- `p` is lax natural for `×`: `(R × S) p' ≤ p R` (freyd `prodMap_outl_le`), `pair_outl` then `dom ≤ 𝟙`. -/
theorem prod_outl_le (h' : Tabulates p' q' ⊤) (R : A ⟶ A') (S : B ⟶ B') :
    pair p' q' (p ≫ R) (q ≫ S) ≫ p' ≤ p ≫ R :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ p' = dom (q ≫ S) ≫ p ≫ R := pair_outl h' _ _
    _ ≤ 𝟙 P ≫ p ≫ R := comp_mono inf_le_left le_rfl
    _ = p ≫ R := Category.id_comp _

/-- `q` is lax natural for `×`: `(R × S) q' ≤ q S`. -/
theorem prod_outr_le (h' : Tabulates p' q' ⊤) (R : A ⟶ A') (S : B ⟶ B') :
    pair p' q' (p ≫ R) (q ≫ S) ≫ q' ≤ q ≫ S :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ q' = dom (p ≫ R) ≫ q ≫ S := pair_outr h' _ _
    _ ≤ 𝟙 P ≫ q ≫ S := comp_mono inf_le_left le_rfl
    _ = q ≫ S := Category.id_comp _

/-- `prod_outl_le` at an entire `S` is an equality, `(R × S) p' = p R`: `q S` is entire. -/
theorem prod_outl (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) (R : A ⟶ A') {S : B ⟶ B'} (hS : dom S = 𝟙 B) :
    pair p' q' (p ≫ R) (q ≫ S) ≫ p' = p ≫ R :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ p' = dom (q ≫ S) ≫ p ≫ R := pair_outl h' _ _
    _ = dom q ≫ p ≫ R := by rw [dom_comp_entire q hS]
    _ = p ≫ R := by rw [dom, inf_of_le_left h.g_entire, Category.id_comp]

/-- `prod_outr_le` at an entire `R` is an equality, `(R × S) q' = q S`. -/
theorem prod_outr (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) {R : A ⟶ A'} (S : B ⟶ B') (hR : dom R = 𝟙 A) :
    pair p' q' (p ≫ R) (q ≫ S) ≫ q' = q ≫ S :=
  calc pair p' q' (p ≫ R) (q ≫ S) ≫ q' = dom (p ≫ R) ≫ q ≫ S := pair_outr h' _ _
    _ = dom p ≫ q ≫ S := by rw [dom_comp_entire p hR]
    _ = q ≫ S := by rw [dom, inf_of_le_left h.f_entire, Category.id_comp]

/-- The product of entire relations is entire: `dom (R × S) = dom ((R × S) p') = dom (dom (q S) p R) = dom p = 𝟙`. -/
theorem prod_entire (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) {R : A ⟶ A'} {S : B ⟶ B'} (hR : dom R = 𝟙 A)
    (hS : dom S = 𝟙 B) : dom (pair p' q' (p ≫ R) (q ≫ S)) = 𝟙 P :=
  calc dom (pair p' q' (p ≫ R) (q ≫ S)) = dom (pair p' q' (p ≫ R) (q ≫ S) ≫ p') :=
        (dom_comp_entire _ (inf_of_le_left h'.f_entire)).symm
    _ = dom (p ≫ R) := by rw [prod_outl h h' R hS]
    _ = 𝟙 P := by rw [dom_comp_entire p hR, dom, inf_of_le_left h.f_entire]

/-- The product of simple relations is simple: `(R × S)° (R × S) ≤ p' R° p° p R p'° ⊓ q' S° q° q S q'° ≤ p' p'° ⊓ q' q'°
    ≤ 𝟙`. -/
theorem prod_simple (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) {R : A ⟶ A'} {S : B ⟶ B'} (hR : R° ≫ R ≤ 𝟙 A')
    (hS : S° ≫ S ≤ 𝟙 B') : (pair p' q' (p ≫ R) (q ≫ S))° ≫ pair p' q' (p ≫ R) (q ≫ S) ≤ 𝟙 P' :=
  have key : ∀ {Y Z : C} {f : P ⟶ Y} {T : Y ⟶ Z} {g : P' ⟶ Z}, f° ≫ f ≤ 𝟙 Y → T° ≫ T ≤ 𝟙 Z →
      ((f ≫ T) ≫ g°)° ≫ (f ≫ T) ≫ g° ≤ g ≫ g° := fun {Y Z f T g} hf hT =>
    calc ((f ≫ T) ≫ g°)° ≫ (f ≫ T) ≫ g° = g ≫ T° ≫ (f° ≫ f) ≫ T ≫ g° := by
          simp only [recip_comp, recip_recip, Category.assoc]
      _ ≤ g ≫ T° ≫ 𝟙 Y ≫ T ≫ g° := comp_mono le_rfl (comp_mono le_rfl (comp_mono hf le_rfl))
      _ = g ≫ (T° ≫ T) ≫ g° := by simp only [Category.id_comp, Category.assoc]
      _ ≤ g ≫ 𝟙 Z ≫ g° := comp_mono le_rfl (comp_mono hT le_rfl)
      _ = g ≫ g° := by rw [Category.id_comp]
  calc (pair p' q' (p ≫ R) (q ≫ S))° ≫ pair p' q' (p ≫ R) (q ≫ S)
      ≤ ((p ≫ R) ≫ p'°)° ≫ (p ≫ R) ≫ p'° ⊓ ((q ≫ S) ≫ q'°)° ≫ (q ≫ S) ≫ q'° :=
        le_inf (comp_mono (recip_mono inf_le_left) inf_le_left) (comp_mono (recip_mono inf_le_right) inf_le_right)
    _ ≤ p' ≫ p'° ⊓ q' ≫ q'° := inf_le_inf (key h.f_simple hR) (key h.g_simple hS)
    _ ≤ 𝟙 P' := h'.joint

/-- Absorption, `≤` half: `⟨X, Y⟩ (T × U) ≤ ⟨X T, Y U⟩`, as `⟨X, Y⟩ p ≤ X` and `⟨X, Y⟩ q ≤ Y`. -/
theorem pair_comp_prod_le (h : Tabulates p q ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (T : A ⟶ A') (U : B ⟶ B') :
    pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U) ≤ pair p' q' (X' ≫ T) (Y' ≫ U) :=
  calc pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U)
      ≤ pair p q X' Y' ≫ (p ≫ T) ≫ p'° ⊓ pair p q X' Y' ≫ (q ≫ U) ≫ q'° :=
        le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)
    _ = (pair p q X' Y' ≫ p) ≫ T ≫ p'° ⊓ (pair p q X' Y' ≫ q) ≫ U ≫ q'° := by simp only [Category.assoc]
    _ = (dom Y' ≫ X') ≫ T ≫ p'° ⊓ (dom X' ≫ Y') ≫ U ≫ q'° := by rw [pair_outl h, pair_outr h]
    _ ≤ (𝟙 X ≫ X') ≫ T ≫ p'° ⊓ (𝟙 X ≫ Y') ≫ U ≫ q'° :=
        inf_le_inf (comp_mono (comp_mono inf_le_left le_rfl) le_rfl) (comp_mono (comp_mono inf_le_left le_rfl) le_rfl)
    _ = pair p' q' (X' ≫ T) (Y' ≫ U) := by simp only [pair, Category.id_comp, Category.assoc]

/-- **(5.4)**, the `≥` half (B&dM p.115): `⟨X T, Y⟩ ≤ ⟨X, Y⟩ (T × 𝟙)`; `T m° = p° (T × 𝟙)` is the converse of
    `prod_outl` at `T° × 𝟙`, then the modular law and `(T × 𝟙) n ≤ q`. -/
theorem pair_prod_fst_ge (h : Tabulates p q ⊤) (hM : Tabulates m n ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (T : A ⟶ A') :
    pair m n (X' ≫ T) Y' ≤ pair p q X' Y' ≫ pair m n (p ≫ T) q :=
  have e : T ≫ m° = p° ≫ pair m n (p ≫ T) q :=
    calc T ≫ m° = (dom n ≫ m ≫ T°)° := by
          rw [dom, inf_of_le_left hM.g_entire, Category.id_comp, recip_comp, recip_recip]
      _ = (pair p q (m ≫ T°) n ≫ p)° := by rw [pair_outl h]
      _ = p° ≫ pair m n (p ≫ T) q := by simp only [pair, recip_comp, recip_inf, recip_recip, Category.assoc]
  have hY : (Y' ≫ n°) ≫ (pair m n (p ≫ T) q)° ≤ Y' ≫ q° :=
    calc (Y' ≫ n°) ≫ (pair m n (p ≫ T) q)° = Y' ≫ (pair m n (p ≫ T) q ≫ n)° := by
          rw [recip_comp (pair m n (p ≫ T) q), Category.assoc]
      _ = Y' ≫ (dom (p ≫ T) ≫ q)° := by rw [pair_outr hM]
      _ ≤ Y' ≫ (𝟙 P ≫ q)° := comp_mono le_rfl (recip_mono (comp_mono inf_le_left le_rfl))
      _ = Y' ≫ q° := by rw [Category.id_comp]
  calc pair m n (X' ≫ T) Y' = (X' ≫ p°) ≫ pair m n (p ≫ T) q ⊓ Y' ≫ n° := by
        rw [pair, Category.assoc, e, Category.assoc]
    _ ≤ (X' ≫ p° ⊓ (Y' ≫ n°) ≫ (pair m n (p ≫ T) q)°) ≫ pair m n (p ≫ T) q := modular _ _ _
    _ ≤ pair p q X' Y' ≫ pair m n (p ≫ T) q := comp_mono (inf_le_inf_left _ hY) le_rfl

/-- **(5.3)** Absorption (B&dM p.114): `⟨X, Y⟩ (T × U) = ⟨X T, Y U⟩`; `≥` factors `T × U` through a product `M` of
    `A'`, `B` as `(T × 𝟙)(𝟙 × U)`, then (5.4) at `P → M` and, swapped, at `M → P'`. -/
theorem pair_comp_prod (h : Tabulates p q ⊤) (h' : Tabulates p' q' ⊤) (hM : Tabulates m n ⊤) (X' : X ⟶ A)
    (Y' : X ⟶ B) (T : A ⟶ A') (U : B ⟶ B') :
    pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U) = pair p' q' (X' ≫ T) (Y' ≫ U) :=
  have hMs : Tabulates n m ⊤ := by simpa only [recip_top] using hM.swap
  have h's : Tabulates q' p' ⊤ := by simpa only [recip_top] using h'.swap
  le_antisymm (pair_comp_prod_le h X' Y' T U)
    (calc pair p' q' (X' ≫ T) (Y' ≫ U) = pair q' p' (Y' ≫ U) (X' ≫ T) := inf_comm _ _
      _ ≤ pair n m Y' (X' ≫ T) ≫ pair q' p' (n ≫ U) m := pair_prod_fst_ge hMs h's _ _ _
      _ = pair m n (X' ≫ T) Y' ≫ pair p' q' (m ≫ 𝟙 A') (n ≫ U) := by
        rw [Category.comp_id]; exact congrArg₂ (· ≫ ·) (inf_comm _ _) (inf_comm _ _)
      _ ≤ (pair p q X' Y' ≫ pair m n (p ≫ T) q) ≫ pair p' q' (m ≫ 𝟙 A') (n ≫ U) :=
        comp_mono (pair_prod_fst_ge h hM _ _ _) le_rfl
      _ ≤ pair p q X' Y' ≫ pair p' q' ((p ≫ T) ≫ 𝟙 A') (q ≫ U) := by
        rw [Category.assoc]; exact comp_mono le_rfl (pair_comp_prod_le hM _ _ _ _)
      _ = pair p q X' Y' ≫ pair p' q' (p ≫ T) (q ≫ U) := by rw [Category.comp_id])

/-- `⟨p, q⟩ = 𝟙`: the projections pair to the identity, `≤` joint monic, `≥` both entire. -/
theorem pair_self (h : Tabulates p q ⊤) : pair p q p q = 𝟙 P := le_antisymm h.joint (le_inf h.f_entire h.g_entire)

omit [∀ X Y : C, OrderTop (X ⟶ Y)] in
/-- A simple `W` distributes over the pair: `W ⟨R, S⟩ = ⟨W R, W S⟩`, `comp_pair_le` as an equality. -/
theorem simple_comp_pair {V : C} {W : V ⟶ X} (hW : W° ≫ W ≤ 𝟙 X) (R : X ⟶ A) (S : X ⟶ B) :
    W ≫ pair p q R S = pair p q (W ≫ R) (W ≫ S) :=
  calc W ≫ pair p q R S = W ≫ R ≫ p° ⊓ W ≫ S ≫ q° := simple_comp_inf hW _ _
    _ = pair p q (W ≫ R) (W ≫ S) := by simp only [pair, Category.assoc]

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
    _ = assocl l₁ l₂ u v r₁ r₂ s t := congrArg (pair u v · (t ≫ r₂)) (inf_comm _ _)

/-- `assocr assocl = 𝟙`: `assocr` is simple, so it distributes over `assocl`'s pairs (`simple_comp_pair`); `pair_outl`,
    `pair_outr` at entire legs read `⟨u l₁, u l₂⟩` and `v`; then `u` out of the inner pair and `pair_self` twice. -/
theorem assocr_assocl (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤) (hR₁ : Tabulates r₁ r₂ ⊤)
    (hR : Tabulates s t ⊤) : assocr l₁ l₂ u v r₁ r₂ s t ≫ assocl l₁ l₂ u v r₁ r₂ s t = 𝟙 L :=
  have simp_comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, f° ≫ f ≤ 𝟙 Y → g° ≫ g ≤ 𝟙 Z → (f ≫ g)° ≫ f ≫ g ≤ 𝟙 Z :=
    fun {X Y Z f g} hf hg =>
    calc (f ≫ g)° ≫ f ≫ g = g° ≫ (f° ≫ f) ≫ g := by simp only [recip_comp, Category.assoc]
      _ ≤ g° ≫ 𝟙 Y ≫ g := comp_mono le_rfl (comp_mono hf le_rfl)
      _ = g° ≫ g := by rw [Category.id_comp]
      _ ≤ 𝟙 Z := hg
  have hu : dom u = 𝟙 L := inf_of_le_left hL.f_entire
  have hv : dom v = 𝟙 L := inf_of_le_left hL.g_entire
  have h1 : dom (u ≫ l₁) = 𝟙 L := by rw [dom_comp_entire u (inf_of_le_left hL₁.f_entire), hu]
  have h2 : dom (u ≫ l₂) = 𝟙 L := by rw [dom_comp_entire u (inf_of_le_left hL₁.g_entire), hu]
  have hY : dom (pair r₁ r₂ (u ≫ l₂) v) = 𝟙 L := pair_entire hR₁ h2 hv
  have hα : (assocr l₁ l₂ u v r₁ r₂ s t)° ≫ assocr l₁ l₂ u v r₁ r₂ s t ≤ 𝟙 R :=
    pair_simple hR (simp_comp hL.f_simple hL₁.f_simple) (pair_simple hR₁ (simp_comp hL.f_simple hL₁.g_simple) hL.g_simple)
  have hs : assocr l₁ l₂ u v r₁ r₂ s t ≫ s = u ≫ l₁ := by rw [assocr, pair_outl hR, hY, Category.id_comp]
  have ht : assocr l₁ l₂ u v r₁ r₂ s t ≫ t = pair r₁ r₂ (u ≫ l₂) v := by rw [assocr, pair_outr hR, h1, Category.id_comp]
  calc assocr l₁ l₂ u v r₁ r₂ s t ≫ assocl l₁ l₂ u v r₁ r₂ s t
      = pair u v (pair l₁ l₂ (assocr l₁ l₂ u v r₁ r₂ s t ≫ s) (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₁))
          (assocr l₁ l₂ u v r₁ r₂ s t ≫ t ≫ r₂) := by rw [assocl, simple_comp_pair hα, simple_comp_pair hα]
    _ = pair u v (pair l₁ l₂ (u ≫ l₁) (u ≫ l₂)) v := by
        rw [← Category.assoc _ t, ← Category.assoc _ t, hs, ht, pair_outl hR₁, pair_outr hR₁, hv, h2, Category.id_comp,
          Category.id_comp]
    _ = pair u v (u ≫ 𝟙 L₁) v := by rw [← simple_comp_pair hL.f_simple, pair_self hL₁]
    _ = 𝟙 L := by rw [Category.comp_id, pair_self hL]

/-- `assocl assocr = 𝟙`: `assocr_assocl` at the swapped tabulations, where `assocr` is `assocl` with the pairs' legs
    exchanged. -/
theorem assocl_assocr (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤) (hR₁ : Tabulates r₁ r₂ ⊤)
    (hR : Tabulates s t ⊤) : assocl l₁ l₂ u v r₁ r₂ s t ≫ assocr l₁ l₂ u v r₁ r₂ s t = 𝟙 R :=
  calc assocl l₁ l₂ u v r₁ r₂ s t ≫ assocr l₁ l₂ u v r₁ r₂ s t
      = assocr r₂ r₁ t s l₂ l₁ v u ≫ assocl r₂ r₁ t s l₂ l₁ v u := congrArg₂ (· ≫ ·) assocr_swap.symm assocr_swap
    _ = 𝟙 R := assocr_assocl (by simpa only [recip_top] using hR₁.swap) (by simpa only [recip_top] using hR.swap)
        (by simpa only [recip_top] using hL₁.swap) (by simpa only [recip_top] using hL.swap)
/-- `assocr` is lax natural for `×`: `((F × G) × H) assocr ≤ assocr (F × (G × H))`. `comp_pair_le` twice, `prod_outl_le`
    and `prod_outr_le` per leg, then absorption (5.3) backwards, inner and outer (through the middle products `K`,
    `K₁`). -/
theorem assocr_nat_le {K K₁ : C} {k₁ : K ⟶ B₁} {k₂ : K ⟶ R₁} {j₁ : K₁ ⟶ B₂} {j₂ : K₁ ⟶ A₃}
    (hR₁ : Tabulates r₁ r₂ ⊤) (hR : Tabulates s t ⊤) (hL₁' : Tabulates l₁' l₂' ⊤) (hL' : Tabulates u' v' ⊤)
    (hR₁' : Tabulates r₁' r₂' ⊤) (hR' : Tabulates s' t' ⊤) (hK : Tabulates k₁ k₂ ⊤) (hK₁ : Tabulates j₁ j₂ ⊤)
    (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂) (H : A₃ ⟶ B₃) :
    pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' ≤
      assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
  calc pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t'
      ≤ pair s' t' (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₁')
          (pair r₁' r₂' (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u' ≫ l₂')
            (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ v')) :=
        (comp_pair_le _ _ _).trans (inf_le_inf_left _ (comp_mono (comp_pair_le _ _ _) le_rfl))
    _ ≤ pair s' t' (u ≫ l₁ ≫ F) (pair r₁' r₂' (u ≫ l₂ ≫ G) (v ≫ H)) :=
        inf_le_inf
          (comp_mono (calc _ = (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u') ≫ l₁' := (Category.assoc ..).symm
            _ ≤ (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) ≫ l₁' := comp_mono (prod_outl_le hL' _ _) le_rfl
            _ = u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G) ≫ l₁' := Category.assoc ..
            _ ≤ u ≫ l₁ ≫ F := comp_mono le_rfl (prod_outl_le hL₁' _ _)) le_rfl)
          (comp_mono (inf_le_inf
            (comp_mono (calc _ = (pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ u') ≫ l₂' :=
                  (Category.assoc ..).symm
              _ ≤ (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) ≫ l₂' := comp_mono (prod_outl_le hL' _ _) le_rfl
              _ = u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G) ≫ l₂' := Category.assoc ..
              _ ≤ u ≫ l₂ ≫ G := comp_mono le_rfl (prod_outr_le hL₁' _ _)) le_rfl)
            (comp_mono (prod_outr_le hL' _ _) le_rfl)) le_rfl)
    _ = pair s' t' ((u ≫ l₁) ≫ F) (pair r₁ r₂ (u ≫ l₂) v ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) := by
        rw [pair_comp_prod hR₁ hR₁' hK₁, Category.assoc, Category.assoc]
    _ = assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
        (pair_comp_prod hR hR' hK _ _ _ _).symm

/-- **Naturality of `assocr`**: `((F × G) × H) assocr = assocr (F × (G × H))`. `≤` is `assocr_nat_le`; `≥` conjugates
    by the isomorphism: `assocr (F × (G × H)) = assocr (F × (G × H)) assocl assocr`, `assocr_nat_le` at the swapped
    tabulations is `(F × (G × H)) assocl ≤ assocl ((F × G) × H)`, and `assocr assocl = 𝟙`. -/
theorem assocr_nat {K K₁ K₂ K₃ : C} {k₁ : K ⟶ B₁} {k₂ : K ⟶ R₁} {j₁ : K₁ ⟶ B₂} {j₂ : K₁ ⟶ A₃} {k₃ : K₂ ⟶ B₃}
    {k₄ : K₂ ⟶ L₁} {j₃ : K₃ ⟶ B₂} {j₄ : K₃ ⟶ A₁} (hL₁ : Tabulates l₁ l₂ ⊤) (hL : Tabulates u v ⊤)
    (hR₁ : Tabulates r₁ r₂ ⊤) (hR : Tabulates s t ⊤) (hL₁' : Tabulates l₁' l₂' ⊤) (hL' : Tabulates u' v' ⊤)
    (hR₁' : Tabulates r₁' r₂' ⊤) (hR' : Tabulates s' t' ⊤) (hK : Tabulates k₁ k₂ ⊤) (hK₁ : Tabulates j₁ j₂ ⊤)
    (hK₂ : Tabulates k₃ k₄ ⊤) (hK₃ : Tabulates j₃ j₄ ⊤) (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂) (H : A₃ ⟶ B₃) :
    pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' =
      assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H)) :=
  have sw : ∀ {T X Y : C} {f : T ⟶ X} {g : T ⟶ Y}, Tabulates f g ⊤ → Tabulates g f ⊤ := fun h => by
    simpa only [recip_top] using h.swap
  le_antisymm (assocr_nat_le hR₁ hR hL₁' hL' hR₁' hR' hK hK₁ F G H)
    (calc assocr l₁ l₂ u v r₁ r₂ s t ≫ pair s' t' (s ≫ F) (t ≫ pair r₁' r₂' (r₁ ≫ G) (r₂ ≫ H))
        = assocr l₁ l₂ u v r₁ r₂ s t ≫ (pair t' s' (t ≫ pair r₂' r₁' (r₂ ≫ H) (r₁ ≫ G)) (s ≫ F) ≫
            assocr r₂' r₁' t' s' l₂' l₁' v' u') ≫ assocl r₂' r₁' t' s' l₂' l₁' v' u' := by
              rw [Category.assoc, assocr_assocl (sw hR₁') (sw hR') (sw hL₁') (sw hL'), Category.comp_id]
              simp only [pair]; ac_rfl
      _ ≤ assocr l₁ l₂ u v r₁ r₂ s t ≫ (assocr r₂ r₁ t s l₂ l₁ v u ≫
            pair v' u' (v ≫ H) (u ≫ pair l₂' l₁' (l₂ ≫ G) (l₁ ≫ F))) ≫ assocl r₂' r₁' t' s' l₂' l₁' v' u' :=
          comp_mono le_rfl (comp_mono (assocr_nat_le (sw hL₁) (sw hL) (sw hR₁') (sw hR') (sw hL₁') (sw hL') hK₂ hK₃
            H G F) le_rfl)
      _ = pair u' v' (u ≫ pair l₁' l₂' (l₁ ≫ F) (l₂ ≫ G)) (v ≫ H) ≫ assocr l₁' l₂' u' v' r₁' r₂' s' t' := by
              rw [show assocr r₂ r₁ t s l₂ l₁ v u = _ from assocr_swap,
                show assocl r₂' r₁' t' s' l₂' l₁' v' u' = _ from assocr_swap.symm, ← Category.assoc, ← Category.assoc, assocr_assocl hL₁ hL hR₁ hR, Category.id_comp]
              simp only [pair]; ac_rfl)

end Assoc

/-- **(5.8)** Cancellation (B&dM p.116): `⟨X, Y⟩ ⟨R, S⟩° = X R° ⊓ Y S°`. `≤`: `p`, `q` simple; `≥` (freyd
    `RelProd.pair_recip_pair`): `⟨R, S⟩ ≥ Δ (R × S)` for the diagonal `Δ = ⟨𝟙, 𝟙⟩` into `D`, absorption (5.3)
    turns `⟨X, Y⟩ (R° × S°)` into `⟨X R°, Y S°⟩`, and `Δ` simple distributes `Δ°` over the meet. -/
theorem pair_recip_pair {Z D N : C} {d₁ d₂ : D ⟶ Z} {k : N ⟶ Z} {l : N ⟶ B} (h : Tabulates p q ⊤)
    (hD : Tabulates d₁ d₂ ⊤) (hN : Tabulates k l ⊤) (X' : X ⟶ A) (Y' : X ⟶ B) (R : Z ⟶ A) (S : Z ⟶ B) :
    pair p q X' Y' ≫ (pair p q R S)° = X' ≫ R° ⊓ Y' ≫ S° :=
  have hΔ1 : pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ d₁ = 𝟙 Z := by
    rw [pair_outl hD]; simp only [dom, Category.id_comp, recip_id, inf_idem]
  have hΔ2 : pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ d₂ = 𝟙 Z := by
    rw [pair_outr hD]; simp only [dom, Category.id_comp, recip_id, inf_idem]
  have hΔs : (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° ≫ pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≤ 𝟙 D :=
    pair_simple hD (by rw [recip_id, Category.id_comp]) (by rw [recip_id, Category.id_comp])
  le_antisymm
    (calc pair p q X' Y' ≫ (pair p q R S)° ≤ (X' ≫ p°) ≫ (R ≫ p°)° ⊓ (Y' ≫ q°) ≫ (S ≫ q°)° :=
          le_inf (comp_mono inf_le_left (recip_mono inf_le_left)) (comp_mono inf_le_right (recip_mono inf_le_right))
      _ = X' ≫ (p° ≫ p) ≫ R° ⊓ Y' ≫ (q° ≫ q) ≫ S° := by simp only [recip_comp, recip_recip, Category.assoc]
      _ ≤ X' ≫ 𝟙 A ≫ R° ⊓ Y' ≫ 𝟙 B ≫ S° :=
          inf_le_inf (comp_mono le_rfl (comp_mono h.f_simple le_rfl)) (comp_mono le_rfl (comp_mono h.g_simple le_rfl))
      _ = X' ≫ R° ⊓ Y' ≫ S° := by simp only [Category.id_comp])
    (calc X' ≫ R° ⊓ Y' ≫ S°
          = ((X' ≫ R°) ≫ d₁°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° ⊓ ((Y' ≫ S°) ≫ d₂°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° := by
            rw [Category.assoc (X' ≫ R°), Category.assoc (Y' ≫ S°), ← recip_comp, ← recip_comp, hΔ1, hΔ2, recip_id,
              Category.comp_id, Category.comp_id]
      _ ≤ ((X' ≫ R°) ≫ d₁° ⊓ (((Y' ≫ S°) ≫ d₂°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))°°) ≫
            (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° := modular _ _ _
      _ ≤ ((X' ≫ R°) ≫ d₁° ⊓ (Y' ≫ S°) ≫ d₂°) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° :=
          comp_mono (inf_le_inf_left _ (by
            rw [recip_recip, Category.assoc]; exact (comp_mono le_rfl hΔs).trans (Category.comp_id _).le)) le_rfl
      _ = (pair p q X' Y' ≫ pair d₁ d₂ (p ≫ R°) (q ≫ S°)) ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z))° := by
          rw [pair_comp_prod h hD hN]; rfl
      _ = pair p q X' Y' ≫ (pair d₁ d₂ (𝟙 Z) (𝟙 Z) ≫ pair p q (d₁ ≫ R) (d₂ ≫ S))° := by
          simp only [pair, recip_comp, recip_inf, recip_recip, Category.assoc]
      _ ≤ pair p q X' Y' ≫ (pair p q R S)° := comp_mono le_rfl (recip_mono
          ((pair_comp_prod_le hD (𝟙 Z) (𝟙 Z) R S).trans_eq (by rw [Category.id_comp, Category.id_comp]))))

end Allegory

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [∀ X Y : C, OrderTop (X ⟶ Y)]
  [DivisionAllegory C] {X Y : C}
open Allegory

/-- **Inductive** (B&dM p.146): `R : X ⟶ X` is inductive when every `Z : W ⟶ X` with `Z / R ≤ Z` is `⊤`. `⊤` is the
    hom-sets' `OrderTop`, an instance argument beside their lattice, since `DivisionAllegory` names no top. -/
def Inductive (R : X ⟶ X) : Prop := ∀ {W : C} (Z : W ⟶ X), Z / R ≤ Z → ⊤ ≤ Z

/-- **Ex 6.13** (companion (6.5a), p.147): `S` inductive and `R R ≤ S R` make `R` inductive; `Z / R` passes the test
    for `S` by the three steps of `divDivCompLe`. -/
theorem inductive_of_comp_le {R S : X ⟶ X} (hS : Inductive S) (h : R ≫ R ≤ S ≫ R) : Inductive R := fun Z hZ =>
  le_trans (hS (Z / R) <| (galois_rdiv R _ _).1 <| le_trans ((galois_rdiv R _ _).1 <|
    calc ((Z / R / S) ≫ R) ≫ R = (Z / R / S) ≫ R ≫ R := Category.assoc _ _ _
      _ ≤ (Z / R / S) ≫ S ≫ R := comp_mono le_rfl h
      _ = ((Z / R / S) ≫ S) ≫ R := (Category.assoc _ _ _).symm
      _ ≤ (Z / R) ≫ R := comp_mono ((galois_rdiv S).l_u_le _) le_rfl
      _ ≤ Z := (galois_rdiv R).l_u_le _) hZ) hZ

/-- **Ex 6.13**, corollary (p.147): below an inductive relation is inductive. -/
theorem inductive_of_le {R S : X ⟶ X} (hS : Inductive S) (h : R ≤ S) : Inductive R :=
  inductive_of_comp_le hS (comp_mono h le_rfl)

/-- **Ex 6.16** (p.147): conjugating an inductive `W` by a map `f` (entire `𝟙 ≤ f f°`, simple `f° f ≤ 𝟙`) is inductive;
    the test relation for `W` is `Z / (W f°)`, which is `(Z / f°) / W`. -/
theorem inductive_conjugate {W : X ⟶ X} {f : Y ⟶ X} (hE : 𝟙 Y ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 X) (hW : Inductive W) :
    Inductive (f ≫ W ≫ f°) := fun {V} Z hZ =>
  have h : (⊤ : V ⟶ X) ≤ Z / f° := hW _ <| by
    rw [← rdiv_comp]
    exact (galois_rdiv f° _ _).1 <| le_trans ((galois_rdiv _ _ _).1 <|
      calc ((Z / W ≫ f°) ≫ f°) ≫ f ≫ W ≫ f° = (Z / W ≫ f°) ≫ (f° ≫ f) ≫ W ≫ f° := by
            simp only [Category.assoc]
        _ ≤ (Z / W ≫ f°) ≫ 𝟙 X ≫ W ≫ f° := comp_mono le_rfl (comp_mono hS le_rfl)
        _ = (Z / W ≫ f°) ≫ W ≫ f° := by rw [Category.id_comp]
        _ ≤ Z := (galois_rdiv _).l_u_le _) hZ
  calc (⊤ : V ⟶ Y) = ⊤ ≫ 𝟙 Y := (Category.comp_id _).symm
    _ ≤ (⊤ : V ⟶ Y) ≫ f ≫ f° := comp_mono le_rfl hE
    _ = ((⊤ : V ⟶ Y) ≫ f) ≫ f° := (Category.assoc _ _ _).symm
    _ ≤ (⊤ : V ⟶ X) ≫ f° := comp_mono le_top le_rfl
    _ ≤ (Z / f°) ≫ f° := comp_mono h le_rfl
    _ ≤ Z := (galois_rdiv _).l_u_le _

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
  calc powerRel m n R ≫ n ≤ (m ≫ R / n) ≫ n := comp_mono inf_le_left le_rfl
    _ ≤ m ≫ R := GaloisConnection.l_u_le (galois_rdiv n) _

/-- `m° P(R) ≤ R n°`: a member of the source has an `R`-image in the target. -/
theorem recip_comp_powerRel_le (R : X ⟶ Y) : m° ≫ powerRel m n R ≤ R ≫ n° :=
  calc m° ≫ powerRel m n R ≤ (n ≫ R°)° := recip_comp_le_recip inf_le_right
    _ = R°° ≫ n° := recip_comp _ _
    _ = R ≫ n° := eq_whisker (recip_recip R) n°

/-- `W ≤ P(R) ⟺ W n ≤ m R ∧ m° W ≤ R n°` (freyd `le_powerRel_iff`): the two divisions read back. -/
theorem le_powerRel_iff {R : X ⟶ Y} {W : A ⟶ B} : W ≤ powerRel m n R ↔ W ≫ n ≤ m ≫ R ∧ m° ≫ W ≤ R ≫ n° :=
  ⟨fun h => ⟨(comp_mono h le_rfl).trans (powerRel_comp_le_comp R),
    (comp_mono le_rfl h).trans (recip_comp_powerRel_le R)⟩,
   fun ⟨h1, h2⟩ => le_inf ((galois_rdiv n).le_u h1) (le_recip_iff.2 ((galois_rdiv m).le_u
     (calc W° ≫ m = (m° ≫ W)° := by rw [recip_comp, recip_recip]
       _ ≤ (R ≫ n°)° := recip_mono h2
       _ = n ≫ R° := by rw [recip_comp, recip_recip])))⟩

/-- **B&dM §5.4**: `P(R°) = P(R)°`, the converse swaps the two divisions. -/
theorem powerRel_recip (R : X ⟶ Y) : powerRel n m R° = (powerRel m n R)° :=
  calc powerRel n m R° = n ≫ R° / m ⊓ (m ≫ R°° / n)° := rfl
    _ = n ≫ R° / m ⊓ (m ≫ R / n)° := le_antisymm (inf_le_inf_left (n ≫ R° / m) (le_of_eq (congrArg recip (congrArg₂ rdiv (whisker_eq m (recip_recip R)) rfl)))) (inf_le_inf_left (n ≫ R° / m) (ge_of_eq (congrArg recip (congrArg₂ rdiv (whisker_eq m (recip_recip R)) rfl))))
    _ = (m ≫ R / n)° ⊓ n ≫ R° / m := inf_comm _ _
    _ = (m ≫ R / n)° ⊓ (n ≫ R° / m)°° := le_antisymm (inf_le_inf_left (m ≫ R / n)° (le_of_eq (Eq.symm (recip_recip _)))) (inf_le_inf_left (m ≫ R / n)° (ge_of_eq (Eq.symm (recip_recip _))))
    _ = (m ≫ R / n ⊓ (n ≫ R° / m)°)° := Eq.symm (recip_inf _ _)
    _ = (powerRel m n R)° := rfl

/-- **B&dM §5.4**: `R ≤ S ⟹ P(R) ≤ P(S)`. -/
theorem powerRel_mono {R S : X ⟶ Y} (h : R ≤ S) : powerRel m n R ≤ powerRel m n S :=
  calc powerRel m n R = m ≫ R / n ⊓ (n ≫ R° / m)° := rfl
    _ ≤ m ≫ S / n ⊓ (n ≫ S° / m)° := inf_le_inf (GaloisConnection.monotone_u (galois_rdiv n) (comp_mono le_rfl h))
      (recip_mono (GaloisConnection.monotone_u (galois_rdiv m) (comp_mono le_rfl (recip_mono h))))
    _ = powerRel m n S := rfl

/-- `𝟙 ≤ P(𝟙)`: a set is related to itself. -/
theorem id_le_powerRel : 𝟙 A ≤ powerRel m m (𝟙 X) :=
  calc 𝟙 A ≤ 𝟙 A ≫ m / m ⊓ (𝟙 A)° := le_inf (GaloisConnection.le_u_l (galois_rdiv m) _) (ge_of_eq recip_id)
    _ ≤ 𝟙 A ≫ m / m ⊓ (𝟙 A ≫ m / m)° := inf_le_inf_left _ (recip_mono (GaloisConnection.le_u_l (galois_rdiv m) _))
    -- `𝟙 m = m = m 𝟙 = m 𝟙°`
    _ = m ≫ 𝟙 X / m ⊓ (m ≫ (𝟙 X)° / m)° := le_antisymm (inf_le_inf (le_of_eq (congrArg₂ rdiv (Eq.trans (Category.id_comp m) (Eq.symm (Category.comp_id m))) rfl)) (le_of_eq (congrArg recip (congrArg₂ rdiv (Eq.trans (Category.id_comp m)
        (Eq.trans (Eq.symm (Category.comp_id m)) (whisker_eq m (Eq.symm recip_id)))) rfl)))) (inf_le_inf (ge_of_eq (congrArg₂ rdiv (Eq.trans (Category.id_comp m) (Eq.symm (Category.comp_id m))) rfl)) (ge_of_eq (congrArg recip (congrArg₂ rdiv (Eq.trans (Category.id_comp m)
        (Eq.trans (Eq.symm (Category.comp_id m)) (whisker_eq m (Eq.symm recip_id)))) rfl))))
    _ = powerRel m m (𝟙 X) := rfl

/-- **B&dM §5.4**, the half of functoriality every membership has: `P(R) P(S) ≤ P(R S)`, by the two cancellations of
    `P(R)` and `P(S)` (freyd `powerRel_comp_le`). -/
theorem powerRel_comp_le (R : X ⟶ Y) (S : Y ⟶ Z) : powerRel m n R ≫ powerRel n k S ≤ powerRel m k (R ≫ S) :=
  -- `P(R) P(S) k ≤ m R S` and `m° P(R) P(S) ≤ R S k°`, each by the two cancellations, read back through the divisions
  calc powerRel m n R ≫ powerRel n k S
        ≤ m ≫ (R ≫ S) / k ⊓ (powerRel m n R ≫ powerRel n k S)°° := le_inf
          (GaloisConnection.le_u (galois_rdiv k) (le_trans (le_of_eq (Category.assoc _ _ _))
            (le_trans (comp_mono le_rfl (powerRel_comp_le_comp S)) (le_trans (ge_of_eq (Category.assoc _ _ _))
              (le_trans (comp_mono (powerRel_comp_le_comp R) le_rfl) (le_of_eq (Category.assoc _ _ _)))))))
          (ge_of_eq (recip_recip _))
    _ ≤ m ≫ (R ≫ S) / k ⊓ (k ≫ (R ≫ S)° / m)° := inf_le_inf_left _ (recip_mono (GaloisConnection.le_u (galois_rdiv m)
      (le_trans (le_of_eq (Eq.trans (whisker_eq _ (Eq.symm (recip_recip m))) (Eq.symm (recip_comp m° _))))
        (le_trans (recip_mono (le_trans (ge_of_eq (Category.assoc _ _ _))
            (le_trans (comp_mono (recip_comp_powerRel_le R) le_rfl) (le_trans (le_of_eq (Category.assoc _ _ _))
              (le_trans (comp_mono le_rfl (recip_comp_powerRel_le S)) (ge_of_eq (Category.assoc _ _ _)))))))
          (le_of_eq (Eq.trans (recip_comp _ _) (eq_whisker (recip_recip k) _)))))))
    _ = powerRel m k (R ≫ S) := rfl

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

/-- `Λ R ∋ = R` (Freyd §2.41): `Λ R` is a map, so `lam_up` at `f = Λ R` reads it back. -/
theorem Λ_eps_eq (R : X ⟶ Y) : lam R ≫ mem Y = R := (lam_up (lam_entire R) (lam_simple R)).1 rfl

/-- `Λ(R ⊔ S) = ⟨ΛR, ΛS⟩ cup` (B&dM p.93, (8.3.2c)) at `cup = Λ(p ∋ ⊔ q ∋)`, the union of a pair of sets: the right
    side is a map (a pair of maps, then `Λ`), and its `∋` is `⟨ΛR, ΛS⟩ (p ∋ ⊔ q ∋) = ΛR ∋ ⊔ ΛS ∋ = R ⊔ S`. -/
theorem lam_sup [∀ X Y : C, OrderTop (X ⟶ Y)] {T : C} {p q : T ⟶ P Y} (h : Tabulates p q ⊤) (R S : X ⟶ Y) :
    lam (R ⊔ S) = pair p q (lam R) (lam S) ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y) :=
  have hd : ∀ {W : C} (U : W ⟶ Y), dom (lam U) = 𝟙 W := fun U => inf_of_le_left (lam_entire U)
  have hE : dom (pair p q (lam R) (lam S) ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y)) = 𝟙 X :=
    (dom_comp_entire (pair p q (lam R) (lam S)) (hd (p ≫ mem Y ⊔ q ≫ mem Y))).trans (pair_entire h (hd R) (hd S))
  ((lam_up (R := R ⊔ S) (inf_eq_left.1 hE)
    (calc (pair p q (lam R) (lam S) ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y))° ≫ pair p q (lam R) (lam S) ≫
            lam (p ≫ mem Y ⊔ q ≫ mem Y)
          = (lam (p ≫ mem Y ⊔ q ≫ mem Y))° ≫ ((pair p q (lam R) (lam S))° ≫ pair p q (lam R) (lam S)) ≫
            lam (p ≫ mem Y ⊔ q ≫ mem Y) := by simp only [recip_comp, Category.assoc]
      _ ≤ (lam (p ≫ mem Y ⊔ q ≫ mem Y))° ≫ 𝟙 T ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y) :=
          comp_mono le_rfl (comp_mono (pair_simple h (lam_simple R) (lam_simple S)) le_rfl)
      _ ≤ 𝟙 (P Y) := by rw [Category.id_comp]; exact lam_simple _)).2
    (calc (pair p q (lam R) (lam S) ≫ lam (p ≫ mem Y ⊔ q ≫ mem Y)) ≫ mem Y
          = (pair p q (lam R) (lam S) ≫ p) ≫ mem Y ⊔ (pair p q (lam R) (lam S) ≫ q) ≫ mem Y := by
            rw [Category.assoc, Λ_eps_eq, DistributiveAllegory.comp_sup, Category.assoc, Category.assoc]
      _ = R ⊔ S := by rw [pair_outl h, pair_outr h, hd, hd, Category.id_comp, Category.id_comp, Λ_eps_eq, Λ_eps_eq])).symm

/-- `est(Q) = ∋ ⊓ ((Q ⊔ 𝟙) / ∋)°` (B&dM 7.1's `max`, `doc/rel-architecture.zh.typ` §1): `s est(Q) b` when `b ∈ s` and
    `b (Q ⊔ 𝟙) a` for every `a ∈ s`. -/
def est (Q : Y ⟶ Y) : P Y ⟶ Y := mem Y ⊓ ((Q ⊔ 𝟙 Y) / mem Y)°

/-- `est(Q) ≤ ∋`: an extremum is a member. -/
theorem est_le_eps (Q : Y ⟶ Y) : est Q ≤ mem Y := inf_le_left

/-- **(7.5)**: `Λ S est(Q) = S ⊓ ((Q ⊔ 𝟙) / S)°`: `Λ S` is simple, so it enters both sides of the meet, and a map
    `Λ S` divides as `(Λ S)°` (`rdiv_map`), so `((Q ⊔ 𝟙) / ∋) (Λ S)° = (Q ⊔ 𝟙) / (Λ S ∋)`. -/
theorem Λ_comp_est (S : X ⟶ Y) (Q : Y ⟶ Y) : lam S ≫ est Q = S ⊓ ((Q ⊔ 𝟙 Y) / S)° :=
  calc lam S ≫ est Q = lam S ≫ mem Y ⊓ lam S ≫ ((Q ⊔ 𝟙 Y) / mem Y)° :=
        simple_comp_inf (lam_simple S) _ _
    _ = S ⊓ (((Q ⊔ 𝟙 Y) / mem Y) ≫ (lam S)°)° := by rw [Λ_eps_eq, recip_comp, recip_recip]
    _ = S ⊓ ((Q ⊔ 𝟙 Y) / mem Y / lam S)° := by
      rw [← rdiv_map (lam_entire S) (lam_simple S)]
    _ = S ⊓ ((Q ⊔ 𝟙 Y) / lam S ≫ mem Y)° := by rw [rdiv_comp]
    _ = S ⊓ ((Q ⊔ 𝟙 Y) / S)° := by rw [Λ_eps_eq]

/-- `Λ R ≤ (∋ / R)°`: `(Λ R)° R = (Λ R)° Λ R ∋ ≤ ∋`, `Λ R` simple. -/
theorem lam_le_recip_rdiv (R : X ⟶ Y) : lam R ≤ (mem Y / R)° :=
  calc lam R = (lam R)°° := (recip_recip _).symm
    _ ≤ (mem Y / R)° := recip_mono <| (galois_rdiv R _ _).1 <|
      calc (lam R)° ≫ R = ((lam R)° ≫ lam R) ≫ mem Y := by rw [Category.assoc, Λ_eps_eq]
        _ ≤ 𝟙 (P Y) ≫ mem Y := comp_mono (lam_simple R) le_rfl
        _ = mem Y := Category.id_comp _

/-- `R° Λ R ≤ ∋°` (freyd `comp_Λ_recip_le_recip_eps` at `R°`): an `R`-preimage of `a` is a member of `Λ R a`. -/
theorem comp_Λ_recip_le_recip_eps (R : X ⟶ Y) : R° ≫ lam R ≤ (mem Y)° :=
  recip_comp_le_recip (lam_le_recip_rdiv R)

/-- `∋° est(Q) ≤ (Q ⊔ 𝟙)°` (freyd `recip_eps_comp_est_le`): the extremum is `Q ⊔ 𝟙`-below every member. -/
theorem recip_eps_comp_est_le (Q : Y ⟶ Y) : (mem Y)° ≫ est Q ≤ (Q ⊔ 𝟙 Y)° :=
  recip_comp_le_recip inf_le_right

/-- `Λ S est(Q) ≤ S`: the extremum of the image of `S` is an `S`-image. -/
theorem Λ_comp_est_le (S : X ⟶ Y) (Q : Y ⟶ Y) : lam S ≫ est Q ≤ S :=
  calc lam S ≫ est Q ≤ lam S ≫ mem Y := comp_mono le_rfl (est_le_eps Q)
    _ = S := Λ_eps_eq S

/-- `S° Λ S est(Q) ≤ (Q ⊔ 𝟙)°` (freyd `recip_comp_Λ_comp_est_le`): by (7.5) `Λ S est(Q) ≤ ((Q ⊔ 𝟙) / S)°`. -/
theorem recip_comp_Λ_comp_est_le (S : X ⟶ Y) (Q : Y ⟶ Y) : S° ≫ lam S ≫ est Q ≤ (Q ⊔ 𝟙 Y)° :=
  recip_comp_le_recip ((Λ_comp_est S Q).le.trans inf_le_right)

/-- The universal property of `est` (B&dM (7.6), freyd `le_Λ_comp_est_iff`): `W ≤ Λ S est(Q) ⟺ W ≤ S ∧ S° W ≤ (Q ⊔ 𝟙)°`,
    (7.5) then the division's Galois connection read under converse. -/
theorem le_Λ_comp_est_iff (S : X ⟶ Y) (Q : Y ⟶ Y) (W : X ⟶ Y) :
    W ≤ lam S ≫ est Q ↔ W ≤ S ∧ S° ≫ W ≤ (Q ⊔ 𝟙 Y)° := by
  rw [Λ_comp_est]
  exact le_inf_iff.trans (and_congr_right' (le_recip_iff.trans ((galois_rdiv S _ _).symm.trans
    (show W° ≫ S ≤ _ ↔ _ by rw [le_recip_iff (R := S° ≫ W), recip_comp, recip_recip]))))

/-- Absorption (B&dM (4.21)): `f Λ(R) = Λ(f R)` for a map `f`, by the universal property at `f Λ(R)`, a map as maps compose. -/
theorem comp_Λ_of_map {W : C} {f : W ⟶ X} (hE : 𝟙 W ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 X) (R : X ⟶ Y) :
    f ≫ lam R = lam (f ≫ R) :=
  (lam_up
    (calc 𝟙 W ≤ f ≫ f° := hE
      _ = f ≫ 𝟙 X ≫ f° := by rw [Category.id_comp]
      _ ≤ f ≫ (lam R ≫ (lam R)°) ≫ f° := comp_mono le_rfl (comp_mono (lam_entire R) le_rfl)
      _ = (f ≫ lam R) ≫ (f ≫ lam R)° := by rw [recip_comp]; simp only [Category.assoc])
    (calc (f ≫ lam R)° ≫ f ≫ lam R = (lam R)° ≫ (f° ≫ f) ≫ lam R := by rw [recip_comp]; simp only [Category.assoc]
      _ ≤ (lam R)° ≫ 𝟙 X ≫ lam R := comp_mono le_rfl (comp_mono hS le_rfl)
      _ = (lam R)° ≫ lam R := by rw [Category.id_comp]
      _ ≤ 𝟙 _ := lam_simple R)).2
    (by rw [Category.assoc, Λ_eps_eq])

/-! #### The transpose read back in a second membership `m : Q ⟶ Y`: `Λ R (Λ m)°`
`Q` is another representation of sets (`Obj`'s sorted arrays, `m = elems ∋`): `Λ R (Λ m)°` sends a point to the `Q`
holding its image set, simple always, entire where `Q` holds that set. -/

/-- `Λ R (Λ m)° ≤ R / m ⊓ (m / R)°` (B&dM 4.6's bound on `Λ`, read in `m`): `(Λ R (Λ m)°) m ≤ Λ R ∋ = R` as `(Λ m)° Λ m ≤ 𝟙`, and
    `(Λ R (Λ m)°)° R = Λ m (Λ R)° R ≤ Λ m ∋ = m` (`comp_Λ_recip_le_recip_eps`). -/
theorem lam_comp_recip_lam_le {Q : C} (R : X ⟶ Y) (m : Q ⟶ Y) :
    lam R ≫ (lam m)° ≤ R / m ⊓ (m / R)° :=
  le_inf
    ((galois_rdiv m _ _).1
      (calc (lam R ≫ (lam m)°) ≫ m = lam R ≫ ((lam m)° ≫ lam m) ≫ mem Y := by rw [Category.assoc, Category.assoc, Λ_eps_eq]
        _ ≤ lam R ≫ 𝟙 (P Y) ≫ mem Y := comp_mono le_rfl (comp_mono (lam_simple m) le_rfl)
        _ = R := by rw [Category.id_comp, Λ_eps_eq]))
    (le_recip_iff.2 ((galois_rdiv R _ _).1
      (calc (lam R ≫ (lam m)°)° ≫ R = lam m ≫ (R° ≫ lam R)° := by simp only [recip_comp, recip_recip, Category.assoc]
        _ ≤ lam m ≫ mem Y := comp_mono le_rfl (le_recip_iff.1 (comp_Λ_recip_le_recip_eps R))
        _ = m := Λ_eps_eq m)))

/-- `(Λ R (Λ m)°) m = R` where `Λ R (Λ m)°` is entire (freyd `Λ_comp_eps`): `≤` by `lam_comp_recip_lam_le`; `≥` as
    `R ≤ (Λ R (Λ m)°)(Λ R (Λ m)°)° R` and `(Λ R)° R ≤ ∋` (`comp_Λ_recip_le_recip_eps`). -/
theorem lam_comp_recip_lam_comp_eq {Q : C} {R : X ⟶ Y} {m : Q ⟶ Y}
    (h : 𝟙 X ≤ (lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)°) : (lam R ≫ (lam m)°) ≫ m = R :=
  le_antisymm ((galois_rdiv m _ _).2 ((lam_comp_recip_lam_le R m).trans inf_le_left))
    (calc R = 𝟙 X ≫ R := (Category.id_comp _).symm
      _ ≤ ((lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)°) ≫ R := comp_mono h le_rfl
      _ = (lam R ≫ (lam m)°) ≫ lam m ≫ (R° ≫ lam R)° := by simp only [recip_comp, recip_recip, Category.assoc]
      _ ≤ (lam R ≫ (lam m)°) ≫ lam m ≫ mem Y :=
          comp_mono le_rfl (comp_mono le_rfl (le_recip_iff.1 (comp_Λ_recip_le_recip_eps R)))
      _ = (lam R ≫ (lam m)°) ≫ m := by rw [Λ_eps_eq])

/-- `Λ R (Λ m)°` is entire for a simple `R` when `Q` holds every set of at most one member, the coreflexive
    `𝟙 ⊓ (∋° \ 𝟙) / ∋`: `𝟙 ≤ Λ R (𝟙 ⊓ (Λ R)° Λ R) (Λ R)°` (modular law), and `∋° (Λ R)° Λ R ∋ = R° R ≤ 𝟙`. -/
theorem id_le_lam_comp_recip_lam {Q : C} {R : X ⟶ Y} (hR : R° ≫ R ≤ 𝟙 Y) {m : Q ⟶ Y}
    (hm : 𝟙 (P Y) ⊓ (mem Y)° \ 𝟙 Y / mem Y ≤ (lam m)° ≫ lam m) :
    𝟙 X ≤ (lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)° :=
  have hs : (mem Y)° ≫ ((lam R)° ≫ lam R) ≫ mem Y ≤ 𝟙 Y :=
    calc (mem Y)° ≫ ((lam R)° ≫ lam R) ≫ mem Y = (lam R ≫ mem Y)° ≫ lam R ≫ mem Y := by
          simp only [recip_comp, Category.assoc]
      _ = R° ≫ R := by rw [Λ_eps_eq]
      _ ≤ 𝟙 Y := hR
  calc 𝟙 X ≤ lam R ≫ (lam R)° := lam_entire R
    _ = (lam R ≫ 𝟙 (P Y) ⊓ lam R) ≫ (lam R)° := by rw [Category.comp_id, inf_idem]
    _ ≤ (lam R ≫ (𝟙 (P Y) ⊓ (lam R)° ≫ lam R)) ≫ (lam R)° := comp_mono (modular' _ _ _) le_rfl
    _ ≤ (lam R ≫ ((lam m)° ≫ lam m)) ≫ (lam R)° := comp_mono (comp_mono le_rfl
        ((inf_le_inf_left _ ((galois_rdiv (mem Y) _ _).1 ((galois_ldiv (mem Y)° _ _).1 hs))).trans hm)) le_rfl
    _ = (lam R ≫ (lam m)°) ≫ (lam R ≫ (lam m)°)° := by simp only [recip_comp, recip_recip, Category.assoc]

/-- `τ = Λ 𝟙`, the singleton map (freyd `singletonMap`). -/
abbrev singletonMap (Y : C) : Y ⟶ P Y := lam (𝟙 Y)

/-- `τ ≤ ∋°`: `τ° = τ° τ ∋ ≤ ∋`, `τ` being simple. -/
theorem singletonMap_le_recip_mem : singletonMap Y ≤ (mem Y)° := le_recip_iff.2 <|
  calc (singletonMap Y)° = (singletonMap Y)° ≫ singletonMap Y ≫ mem Y := by rw [Λ_eps_eq, Category.comp_id]
    _ = ((singletonMap Y)° ≫ singletonMap Y) ≫ mem Y := (Category.assoc ..).symm
    _ ≤ 𝟙 (P Y) ≫ mem Y := comp_mono (lam_simple _) le_rfl
    _ = mem Y := Category.id_comp _

/-- **thin-up** (§8.1.1, p.80): `X ≤ Λ S thin(Q) ⟺ X ∋ ≤ S ∧ S° X ≤ Q° ∋°`. `⟸`: `X ≤ Λ S (Λ S)° X` (`Λ S` entire), and
    `(Λ S)° X` passes both halves of `thin` by `(Λ S)° S ≤ ∋` and `∋° (Λ S)° = S°`. -/
theorem le_lam_comp_thin_iff (S : X ⟶ Y) (Q : Y ⟶ Y) (W : X ⟶ P Y) :
    W ≤ lam S ≫ thin (mem Y) Q ↔ W ≫ mem Y ≤ S ∧ S° ≫ W ≤ Q° ≫ (mem Y)° :=
  ⟨fun h => ⟨calc W ≫ mem Y ≤ lam S ≫ thin (mem Y) Q ≫ mem Y := (comp_mono h le_rfl).trans (Category.assoc ..).le
        _ ≤ lam S ≫ mem Y := comp_mono le_rfl (thin_comp_le _ _)
        _ = S := Λ_eps_eq S,
      calc S° ≫ W ≤ (S° ≫ lam S) ≫ thin (mem Y) Q := (comp_mono le_rfl h).trans (Category.assoc ..).symm.le
        _ ≤ (mem Y)° ≫ thin (mem Y) Q := comp_mono (comp_Λ_recip_le_recip_eps S) le_rfl
        _ ≤ Q° ≫ (mem Y)° := recip_comp_thin_le _ _⟩,
   fun ⟨h1, h2⟩ =>
    calc W = 𝟙 X ≫ W := (Category.id_comp _).symm
      _ ≤ (lam S ≫ (lam S)°) ≫ W := comp_mono (lam_entire S) le_rfl
      _ = lam S ≫ (lam S)° ≫ W := Category.assoc ..
      _ ≤ lam S ≫ thin (mem Y) Q := comp_mono le_rfl <| le_inf ((galois_rdiv (mem Y) _ _).1 <|
          calc ((lam S)° ≫ W) ≫ mem Y = (lam S)° ≫ W ≫ mem Y := Category.assoc ..
            _ ≤ (lam S)° ≫ lam S ≫ mem Y := comp_mono le_rfl (h1.trans (Λ_eps_eq S).symm.le)
            _ = ((lam S)° ≫ lam S) ≫ mem Y := (Category.assoc ..).symm
            _ ≤ 𝟙 (P Y) ≫ mem Y := comp_mono (lam_simple S) le_rfl
            _ = mem Y := Category.id_comp _) ((galois_ldiv (mem Y)° _ _).1 <|
          calc (mem Y)° ≫ (lam S)° ≫ W = S° ≫ W := by rw [← Category.assoc, ← recip_comp, Λ_eps_eq]
            _ ≤ Q° ≫ (mem Y)° := h2)⟩

/-- **thin-intro**, **thin-intro-up1**, **thin-intro-up2** (§8.1.2, p.81): `𝟙 ≤ Q ≤ R`, `R R ≤ R` give `est(R) = thin(Q) est(R)`. `≤` is `𝟙 ≤ thin(Q)`
    (8.1.2a); `≥` takes both halves of `est`: `thin(Q) est(R) ≤ ∋` (8.1.2b), and `(thin(Q) est(R))° ∋ ≤ R ⊔ 𝟙` since
    `thin(Q)° ∋ ≤ ∋ Q` and `(R ⊔ 𝟙) Q ≤ R` (8.1.2c). -/
theorem est_eq_thin_comp_est {Q R : Y ⟶ Y} (hQ : 𝟙 Y ≤ Q) (hQR : Q ≤ R) (hR : R ≫ R ≤ R) :
    est R = thin (mem Y) Q ≫ est R :=
  le_antisymm
    (calc est R = 𝟙 (P Y) ≫ est R := (Category.id_comp _).symm
      _ ≤ thin (mem Y) Q ≫ est R := comp_mono (id_le_thin _ hQ) le_rfl)
    (le_inf ((comp_mono le_rfl (est_le_eps R)).trans (thin_comp_le _ _)) <| le_recip_iff.2 <| (galois_rdiv (mem Y) _ _).1 <|
      calc (thin (mem Y) Q ≫ est R)° ≫ mem Y = (est R)° ≫ ((mem Y)° ≫ thin (mem Y) Q)° := by
            simp only [recip_comp, recip_recip, Category.assoc]
        _ ≤ (est R)° ≫ (Q° ≫ (mem Y)°)° := comp_mono le_rfl (recip_mono (recip_comp_thin_le _ _))
        _ = ((est R)° ≫ mem Y) ≫ Q := by rw [recip_comp, recip_recip, recip_recip, Category.assoc]
        _ ≤ (R ⊔ 𝟙 Y) ≫ Q := comp_mono ((galois_rdiv (mem Y) _ _).2 (le_recip_iff.1 inf_le_right)) le_rfl
        _ = R ≫ Q ⊔ 𝟙 Y ≫ Q := DistributiveAllegory.sup_comp _ _ _
        _ ≤ R ⊔ 𝟙 Y := sup_le ((comp_mono le_rfl hQR).trans hR |>.trans le_sup_left)
            (((Category.id_comp Q).le.trans hQR).trans le_sup_left))

/-- **thin-82** (8.2) (§8.1.3, p.82): `est(Q) τ ≤ thin(Q)` for reflexive `Q`: keeping one extremum is a thinning, since
    `est(Q) τ ∋ = est(Q) ≤ ∋` and `∋° est(Q) τ ≤ Q° τ ≤ Q° ∋°`. -/
theorem est_comp_singletonMap_le_thin {Q : Y ⟶ Y} (hQ : 𝟙 Y ≤ Q) : est Q ≫ singletonMap Y ≤ thin (mem Y) Q :=
  le_inf ((galois_rdiv (mem Y) _ _).1 <|
      calc (est Q ≫ singletonMap Y) ≫ mem Y = est Q := by rw [Category.assoc, Λ_eps_eq, Category.comp_id]
        _ ≤ mem Y := est_le_eps Q)
    ((galois_ldiv (mem Y)° _ _).1 <|
      calc (mem Y)° ≫ est Q ≫ singletonMap Y = ((est Q)° ≫ mem Y)° ≫ singletonMap Y := by rw [recip_comp, recip_recip, Category.assoc]
        _ ≤ (Q ⊔ 𝟙 Y)° ≫ singletonMap Y := comp_mono (recip_mono ((galois_rdiv (mem Y) _ _).2 (le_recip_iff.1 inf_le_right))) le_rfl
        _ ≤ Q° ≫ (mem Y)° := comp_mono (by rw [sup_eq_left.2 hQ]) singletonMap_le_recip_mem)

/-- **thin-83** (8.3) (§8.1.3, p.83): `S° S ⊓ (R ⊔ 𝟙) ≤ Q` gives `Λ S est(R) τ ≤ Λ S thin(Q)`. By thin-up: `Λ S est(R) τ ∋ =
    Λ S est(R) ≤ S`, and `S° Λ S est(R) = S° (S ⊓ ((R ⊔ 𝟙) / S)°) ≤ S° S ⊓ (R ⊔ 𝟙)°` (7.5), then `τ ≤ ∋°`. -/
theorem lam_comp_est_comp_singletonMap_le_thin (S : X ⟶ Y) {Q R : Y ⟶ Y} (h : S° ≫ S ⊓ (R ⊔ 𝟙 Y) ≤ Q) :
    lam S ≫ est R ≫ singletonMap Y ≤ lam S ≫ thin (mem Y) Q :=
  (le_lam_comp_thin_iff S Q _).2
    ⟨calc (lam S ≫ est R ≫ singletonMap Y) ≫ mem Y = lam S ≫ est R := by rw [Category.assoc, Category.assoc, Λ_eps_eq, Category.comp_id]
        _ ≤ lam S ≫ mem Y := comp_mono le_rfl (est_le_eps R)
        _ = S := Λ_eps_eq S,
     calc S° ≫ lam S ≫ est R ≫ singletonMap Y = (S° ≫ (S ⊓ ((R ⊔ 𝟙 Y) / S)°)) ≫ singletonMap Y := by rw [← Category.assoc (lam S), Λ_comp_est, Category.assoc]
        _ ≤ (S° ≫ S ⊓ S° ≫ ((R ⊔ 𝟙 Y) / S)°) ≫ singletonMap Y :=
          comp_mono (le_inf (comp_mono le_rfl inf_le_left) (comp_mono le_rfl inf_le_right)) le_rfl
        _ = (S° ≫ S ⊓ (((R ⊔ 𝟙 Y) / S) ≫ S)°) ≫ singletonMap Y := by rw [recip_comp]
        _ ≤ (S° ≫ S ⊓ (R ⊔ 𝟙 Y)°) ≫ singletonMap Y :=
          comp_mono (inf_le_inf_left _ (recip_mono ((galois_rdiv S).l_u_le _))) le_rfl
        _ = (S° ≫ S ⊓ (R ⊔ 𝟙 Y))° ≫ singletonMap Y := by rw [recip_inf, recip_comp, recip_recip]
        _ ≤ Q° ≫ (mem Y)° := comp_mono (recip_mono h) singletonMap_le_recip_mem⟩

/-- The existential image `E(S) = Λ(∋ S) : P X → P Y` (B&dM §5.1): the set of the `S`-images of the members. -/
def existsImage (S : X ⟶ Y) : P X ⟶ P Y := lam (mem X ≫ S)

/-- `Λ(R) E(S) = Λ(R S)`: absorption of the map `Λ R`, then `Λ(R) ∋ = R`. -/
theorem lam_comp_existsImage {W : C} (R : W ⟶ X) (S : X ⟶ Y) : lam R ≫ existsImage S = lam (R ≫ S) :=
  calc lam R ≫ existsImage S = lam (lam R ≫ mem X ≫ S) := comp_Λ_of_map (lam_entire R) (lam_simple R) _
    _ = lam (R ≫ S) := by rw [← Category.assoc, Λ_eps_eq]

/-- **thin-84** (8.4) (§8.1.3, companion PDF p.85): `P(thin(Q)) union ≤ union thin(Q)` with `union = E(∋) = Λ(∋ ∋)`:
    thinning each member set, then the union, is a thinning of the union. thin-up at `S = ∋ ∋`, one calc per condition. -/
theorem powerRel_thin_comp_existsImage_le (Q : Y ⟶ Y) : powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y) ≤ existsImage (mem Y) ≫ thin (mem Y) Q :=
  have hU : existsImage (mem Y) ≫ mem Y = mem (P Y) ≫ mem Y := Λ_eps_eq _
  (le_lam_comp_thin_iff (mem (P Y) ≫ mem Y) Q _).2
    ⟨calc (powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)) ≫ mem Y
          -- union ∋ = ∋ ∋
          = (powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ mem (P Y)) ≫ mem Y := by rw [Category.assoc, hU, Category.assoc]
        -- P(R) ∋ ≤ ∋ R
        _ ≤ (mem (P Y) ≫ thin (mem Y) Q) ≫ mem Y := comp_mono (powerRel_comp_le_comp _) le_rfl
        -- thin(Q) ∋ ≤ ∋
        _ ≤ mem (P Y) ≫ mem Y := (Category.assoc ..).trans_le (comp_mono le_rfl (thin_comp_le _ _)),
     calc (mem (P Y) ≫ mem Y)° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q) ≫ existsImage (mem Y)
          -- (R S)° = S° R°
          = (mem Y)° ≫ ((mem (P Y))° ≫ powerRel (mem (P Y)) (mem (P Y)) (thin (mem Y) Q)) ≫ existsImage (mem Y) := by rw [recip_comp]; simp only [Category.assoc]
        -- ∋° P(R) ≤ R ∋°
        _ ≤ (mem Y)° ≫ (thin (mem Y) Q ≫ (mem (P Y))°) ≫ existsImage (mem Y) :=
          comp_mono le_rfl (comp_mono (recip_comp_powerRel_le _) le_rfl)
        -- ∋° thin(Q) ≤ Q° ∋°
        _ ≤ (Q° ≫ (mem Y)°) ≫ (mem (P Y))° ≫ existsImage (mem Y) :=
          by simp only [Category.assoc]; rw [← Category.assoc (mem Y)°, ← Category.assoc Q°]
             exact comp_mono (recip_comp_thin_le _ _) le_rfl
        -- (R S)° = S° R°
        _ = Q° ≫ (mem (P Y) ≫ mem Y)° ≫ existsImage (mem Y) := by rw [recip_comp (mem (P Y))]; simp only [Category.assoc]
        -- union ∋ = ∋ ∋
        _ = Q° ≫ (existsImage (mem Y) ≫ mem Y)° ≫ existsImage (mem Y) := by rw [hU]
        -- (union S)° = S° union°
        _ = Q° ≫ (mem Y)° ≫ (existsImage (mem Y))° ≫ existsImage (mem Y) := by rw [recip_comp]; simp only [Category.assoc]
        -- union = E(∋) = Λ(∋ ∋), simple
        _ ≤ Q° ≫ (mem Y)° := comp_mono le_rfl ((comp_mono le_rfl (lam_simple (mem (P Y) ≫ mem Y))).trans_eq (Category.comp_id _))⟩

/-- **filter-step**, **takewhile-step** (B&dM Ex 7.41, 7.39; companion p.63, p.56): the extremum of a two-branch join over
    a coreflexive partition `U ⊔ V = 𝟙`, `U ⊓ V = ⊥`, `R` a map: `Λ(U R ⊔ S) est(Q) = U R ⊔ V S`, where the `R` branch
    beats the `S` one (`S° R ≤ (Q ⊔ 𝟙)°`) strictly (`S° R ⊓ (Q ⊔ 𝟙) = ⊥`). (7.5), then each side by the partition. -/
theorem lam_sup_comp_est {R S : X ⟶ Y} {U V : X ⟶ X} (Q : Y ⟶ Y) (hR : R° ≫ R ≤ 𝟙 Y) (hS : S° ≫ S ≤ 𝟙 Y)
    (hb : S° ≫ R ≤ (Q ⊔ 𝟙 Y)°) (hs : (S° ≫ R) ⊓ (Q ⊔ 𝟙 Y) = ⊥) (hRe : 𝟙 X ≤ R ≫ R°) (hUV : U ⊔ V = 𝟙 X)
    (hUV' : U ⊓ V = ⊥) : lam (U ≫ R ⊔ S) ≫ est Q = U ≫ R ⊔ V ≫ S :=
  have hU1 : U ≤ 𝟙 X := le_sup_left.trans hUV.le
  have hV1 : V ≤ 𝟙 X := le_sup_right.trans hUV.le
  have hU : U ≤ R ≫ R° := hU1.trans hRe
  have cl : ∀ {W : X ⟶ X} {Z : C} (T : X ⟶ Z), W ≤ 𝟙 X → W ≫ T ≤ T :=
    fun T h => (comp_mono h le_rfl).trans (Category.id_comp T).le
  have hUV0 : U ≫ V = ⊥ :=
    le_bot_iff.1 ((le_inf ((comp_mono le_rfl hV1).trans (Category.comp_id U).le) (cl V hU1)).trans hUV'.le)
  have hVU0 : V ≫ U = ⊥ :=
    le_bot_iff.1 ((le_inf (cl U hV1) ((comp_mono le_rfl hU1).trans (Category.comp_id V).le)).trans hUV'.le)
  have hid : 𝟙 Y ≤ (Q ⊔ 𝟙 Y)° := recip_id.symm.le.trans (recip_mono le_sup_right)
  have hX : (U ≫ R)° = R° ≫ U := by rw [recip_comp, corefl_recip hU1]
  le_antisymm
    (by
      have hT : ((Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S)) ≫ (U ≫ R ⊔ S) ≤ Q ⊔ 𝟙 Y := (galois_rdiv _ _ _).2 le_rfl
      rw [Λ_comp_est]
      generalize (Q ⊔ 𝟙 Y) / (U ≫ R ⊔ S) = T at hT ⊢
      -- under `U` the `S` branch loses: `U ≤ (U R)(U R)°`, then the modular law and strictness
      have hUS : U ≫ (S ⊓ T°) ≤ ⊥ :=
        calc U ≫ (S ⊓ T°) = (U ≫ U ≫ U) ≫ (S ⊓ T°) := by rw [corefl_comp_self hU1, corefl_comp_self hU1]
          _ ≤ (U ≫ (R ≫ R°) ≫ U) ≫ (S ⊓ T°) := comp_mono (comp_mono le_rfl (comp_mono hU le_rfl)) le_rfl
          _ = (U ≫ R) ≫ (U ≫ R)° ≫ (S ⊓ T°) := by rw [hX]; simp only [Category.assoc]
          _ ≤ (U ≫ R) ≫ ((U ≫ R)° ≫ S ⊓ (U ≫ R)° ≫ T°) := comp_mono le_rfl (comp_inf_le _ _ _)
          _ ≤ (U ≫ R) ≫ ((S° ≫ R)° ⊓ (Q ⊔ 𝟙 Y)°) := comp_mono le_rfl (inf_le_inf
              (by rw [hX, Category.assoc, recip_comp, recip_recip]; exact comp_mono le_rfl (cl S hU1))
              (by rw [← recip_comp]; exact recip_mono ((comp_mono le_rfl le_sup_left).trans hT)))
          _ = ⊥ := by rw [← recip_inf, hs, DistributiveAllegory.recip_bot, DistributiveAllegory.comp_bot]
      calc (U ≫ R ⊔ S) ⊓ T° = (U ⊔ V) ≫ ((U ≫ R ⊔ S) ⊓ T°) := by rw [hUV, Category.id_comp]
        _ = (U ≫ ((U ≫ R) ⊓ T°) ⊔ U ≫ (S ⊓ T°)) ⊔ V ≫ ((U ≫ R ⊔ S) ⊓ T°) := by
            rw [DistributiveAllegory.sup_comp, inf_sup_right, DistributiveAllegory.comp_sup]
        _ ≤ (U ≫ R ⊔ ⊥) ⊔ V ≫ S := sup_le_sup (sup_le_sup ((comp_mono le_rfl inf_le_left).trans
              (by rw [← Category.assoc, corefl_comp_self hU1])) hUS)
            ((comp_mono le_rfl inf_le_left).trans (by
              rw [DistributiveAllegory.comp_sup, ← Category.assoc, hVU0, DistributiveAllegory.bot_comp, bot_sup_eq]))
        _ = U ≫ R ⊔ V ≫ S := by rw [sup_bot_eq])
    ((le_Λ_comp_est_iff _ _ _).2 ⟨sup_le_sup le_rfl (cl S hV1), by
      rw [DistributiveAllegory.recip_sup, hX, DistributiveAllegory.sup_comp, DistributiveAllegory.comp_sup, DistributiveAllegory.comp_sup]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · -- the kept branch against itself: `R` simple
        calc (R° ≫ U) ≫ U ≫ R = R° ≫ U ≫ R := by rw [Category.assoc, ← Category.assoc U, corefl_comp_self hU1]
          _ ≤ R° ≫ R := comp_mono le_rfl (cl R hU1)
          _ ≤ (Q ⊔ 𝟙 Y)° := hR.trans hid
      · -- `U V = ⊥`
        rw [Category.assoc, ← Category.assoc U, hUV0, DistributiveAllegory.bot_comp, DistributiveAllegory.comp_bot]
        exact bot_le
      · -- the beat premise
        exact (comp_mono le_rfl (cl R hU1)).trans hb
      · -- `S` simple
        exact (comp_mono le_rfl (cl S hV1)).trans (hS.trans hid)⟩)

variable {Z : C}

/-- A leg of `P(R S) ≤ P(R) P(S)` (freyd `powerRel_leg_bound`): for `x` simple, `z` a map and `∋° x° z ≤ R S'° ∋°`, the
    leg `x° Λ W`, `W = x ∋ R ⊓ z ∋ S'`, is below `P(R)`. Its `∋`-half is `x` simple; its `∋°`-half shunts the maps
    `Λ W` and `z` and closes by the modular law. -/
theorem recip_comp_lam_le_powerRel {T : C} {x : T ⟶ P X} {z : T ⟶ P Z} (hxS : x° ≫ x ≤ 𝟙 (P X))
    (hzE : 𝟙 T ≤ z ≫ z°) (hzS : z° ≫ z ≤ 𝟙 (P Z)) (R : X ⟶ Y) (S' : Z ⟶ Y) {W : T ⟶ Y}
    (hW : W = x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S') (h : (mem X)° ≫ x° ≫ z ≤ R ≫ S'° ≫ (mem Z)°) :
    x° ≫ lam W ≤ powerRel (mem X) (mem Y) R :=
  le_powerRel_iff.2
    ⟨calc (x° ≫ lam W) ≫ mem Y = x° ≫ W := by rw [Category.assoc, Λ_eps_eq]
       _ ≤ x° ≫ x ≫ mem X ≫ R := comp_mono le_rfl (hW.trans_le inf_le_left)
       _ = (x° ≫ x) ≫ mem X ≫ R := (Category.assoc ..).symm
       _ ≤ 𝟙 (P X) ≫ mem X ≫ R := comp_mono hxS le_rfl
       _ = mem X ≫ R := Category.id_comp _,
     calc (mem X)° ≫ x° ≫ lam W = ((mem X)° ≫ x°) ≫ lam W := (Category.assoc ..).symm
       _ ≤ R ≫ (mem Y)° := (galois_comp_map (lam_entire W) (lam_simple W)).l_le <|
         calc (mem X)° ≫ x° ≤ (R ≫ S'° ≫ (mem Z)° ≫ z°) ⊓ ((mem X)° ≫ x°) := le_inf
               (((galois_comp_map hzE hzS).le_u ((Category.assoc ..).le.trans h)).trans_eq
                 (by simp only [Category.assoc]))
               le_rfl
           _ ≤ R ≫ (S'° ≫ (mem Z)° ≫ z° ⊓ R° ≫ (mem X)° ≫ x°) := modular' R _ _
           _ = R ≫ W° := by rw [inf_comm, hW, recip_inf]; simp only [recip_comp, Category.assoc]
           _ = (R ≫ (mem Y)°) ≫ (lam W)° := by rw [Category.assoc, ← recip_comp, Λ_eps_eq]⟩

section Tabular
variable [Tabular C]

/-- **B&dM §5.4**: `P(𝟙) = 𝟙` at `∋`, whose maps `Λ` tells apart: `f = Λ(f ∋) = Λ(g ∋) = g` (`lam_up`). -/
theorem powerRel_id : powerRel (mem X) (mem X) (𝟙 X) = 𝟙 (P X) :=
  powerRel_id_of_ext fun hfE hfS hgE hgS h => ((lam_up hfE hfS).2 rfl).trans ((lam_up hgE hgS).2 h.symm).symm

/-- **B&dM §5.4**: `P(R) P(S) = P(R S)`. `≤` is `powerRel_comp_le`; `≥` tabulates `P(R S) = x° z` and factors it through
    `h = Λ(x ∋ R ⊓ z ∋ S°)`: `x° z ≤ x° h h° z`, `x° h ≤ P(R)` and `z° h ≤ P(S°) = P(S)°`, the two legs (freyd
    `powerRel_comp`). -/
theorem powerRel_comp (R : X ⟶ Y) (S : Y ⟶ Z) :
    powerRel (mem X) (mem Y) R ≫ powerRel (mem Y) (mem Z) S = powerRel (mem X) (mem Z) (R ≫ S) := by
  refine le_antisymm (powerRel_comp_le R S) ?_
  obtain ⟨T, x, z, hxE, hxS, hzE, hzS, hxz, -⟩ := Tabular.tabulate (powerRel (mem X) (mem Z) (R ≫ S))
  have hx : x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°) ≤ powerRel (mem X) (mem Y) R :=
    recip_comp_lam_le_powerRel hxS hzE hzS R S° rfl <|
      calc (mem X)° ≫ x° ≫ z = (mem X)° ≫ powerRel (mem X) (mem Z) (R ≫ S) := by rw [hxz]
        _ ≤ (R ≫ S) ≫ (mem Z)° := recip_comp_powerRel_le _
        _ = R ≫ S°° ≫ (mem Z)° := by rw [recip_recip, Category.assoc]
  have hz : z° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°) ≤ (powerRel (mem Y) (mem Z) S)° := by
    rw [inf_comm, ← powerRel_recip]
    exact recip_comp_lam_le_powerRel hzS hxE hxS S° R rfl <|
      calc (mem Z)° ≫ z° ≫ x = ((x° ≫ z) ≫ mem Z)° := by simp only [recip_comp, recip_recip, Category.assoc]
        _ ≤ (mem X ≫ R ≫ S)° := recip_mono (by rw [hxz]; exact powerRel_comp_le_comp _)
        _ = S° ≫ R° ≫ (mem X)° := by simp only [recip_comp, Category.assoc]
  calc powerRel (mem X) (mem Z) (R ≫ S) = x° ≫ z := hxz.symm
    _ = x° ≫ 𝟙 T ≫ z := by rw [Category.id_comp]
    _ ≤ x° ≫ (lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°) ≫ (lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°))°) ≫ z :=
        comp_mono le_rfl (comp_mono (lam_entire _) le_rfl)
    _ = (x° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°)) ≫ (z° ≫ lam (x ≫ mem X ≫ R ⊓ z ≫ mem Z ≫ S°))° := by
        rw [recip_comp, recip_recip]; simp only [Category.assoc]
    _ ≤ powerRel (mem X) (mem Y) R ≫ (powerRel (mem Y) (mem Z) S)°° := comp_mono hx (recip_mono hz)
    _ = powerRel (mem X) (mem Y) R ≫ powerRel (mem Y) (mem Z) S := by rw [recip_recip]

/-- **B&dM §5.4**: `P(f) = E(f)` for a map `f`: `E(f) = Λ(∋ f)` is a map below `P(f)`, and `P(f)` is simple,
    `P(f)° P(f) = P(f° f) ≤ P(𝟙) = 𝟙`, so the map is all of it. -/
theorem powerRel_eq_existsImage {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Y) :
    powerRel (mem X) (mem Y) f = existsImage f :=
  have hle : existsImage f ≤ powerRel (mem X) (mem Y) f := le_powerRel_iff.2
    ⟨(Λ_eps_eq _).le,
     calc (mem X)° ≫ existsImage f = 𝟙 X ≫ (mem X)° ≫ existsImage f := (Category.id_comp _).symm
       _ ≤ (f ≫ f°) ≫ (mem X)° ≫ existsImage f := comp_mono hE le_rfl
       _ = f ≫ (mem X ≫ f)° ≫ lam (mem X ≫ f) := by rw [recip_comp]; simp only [existsImage, Category.assoc]
       _ ≤ f ≫ (mem Y)° := comp_mono le_rfl (comp_Λ_recip_le_recip_eps _)⟩
  le_antisymm
    (calc powerRel (mem X) (mem Y) f = 𝟙 (P X) ≫ powerRel (mem X) (mem Y) f := (Category.id_comp _).symm
      _ ≤ (existsImage f ≫ (existsImage f)°) ≫ powerRel (mem X) (mem Y) f :=
          comp_mono (lam_entire (mem X ≫ f)) le_rfl
      _ ≤ (existsImage f ≫ (powerRel (mem X) (mem Y) f)°) ≫ powerRel (mem X) (mem Y) f :=
          comp_mono (comp_mono le_rfl (recip_mono hle)) le_rfl
      _ = existsImage f ≫ powerRel (mem Y) (mem X) f° ≫ powerRel (mem X) (mem Y) f := by
          rw [powerRel_recip, Category.assoc]
      _ = existsImage f ≫ powerRel (mem Y) (mem Y) (f° ≫ f) := by rw [powerRel_comp]
      _ ≤ existsImage f ≫ powerRel (mem Y) (mem Y) (𝟙 Y) := comp_mono le_rfl (powerRel_mono hS)
      _ = existsImage f := by rw [powerRel_id, Category.comp_id])
    hle

/-- **B&dM §5.4**: `Λ(R f) = Λ(R) P(f)` for a map `f` (`Λ(R inl) = Λ(R) P(inl)` at a coproduct): `P(f) = E(f)`,
    then absorption. -/
theorem lam_comp_map {W : C} {f : X ⟶ Y} (hE : 𝟙 X ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 Y) (R : W ⟶ X) :
    lam (R ≫ f) = lam R ≫ powerRel (mem X) (mem Y) f :=
  calc lam (R ≫ f) = lam R ≫ existsImage f := (lam_comp_existsImage R f).symm
    _ = lam R ≫ powerRel (mem X) (mem Y) f := by rw [powerRel_eq_existsImage hE hS]

/-- Two simple arrows with the same members agree: `x ∋ = z ∋ ⟹ x° z ≤ 𝟙`, as `x° z ≤ P(𝟙) = 𝟙` by its two halves. -/
theorem recip_comp_le_id_of_mem {W : C} {x z : W ⟶ P X} (hx : x° ≫ x ≤ 𝟙 (P X)) (hz : z° ≫ z ≤ 𝟙 (P X))
    (h : x ≫ mem X = z ≫ mem X) : x° ≫ z ≤ 𝟙 (P X) :=
  ((le_powerRel_iff (m := mem X) (n := mem X) (R := 𝟙 X)).2
    ⟨calc (x° ≫ z) ≫ mem X = (x° ≫ x) ≫ mem X := by rw [Category.assoc, ← h, Category.assoc]
       _ ≤ 𝟙 (P X) ≫ mem X := comp_mono hx le_rfl
       _ = mem X ≫ 𝟙 X := by rw [Category.id_comp, Category.comp_id],
     calc (mem X)° ≫ x° ≫ z = (x ≫ mem X)° ≫ z := by rw [recip_comp, Category.assoc]
       _ = (z ≫ mem X)° ≫ z := by rw [h]
       _ = (mem X)° ≫ z° ≫ z := by rw [recip_comp, Category.assoc]
       _ ≤ (mem X)° ≫ 𝟙 (P X) := comp_mono le_rfl hz
       _ = 𝟙 X ≫ (mem X)° := by rw [Category.id_comp, Category.comp_id]⟩).trans_eq powerRel_id

/-- `Λ` is fixed by its restriction to a coreflexive `D`: `D R = D R' ⟹ D Λ(R) = D Λ(R')`. Both sides are simple
    with the same members, so `x° z ≤ 𝟙`, and `z` is entire on `D`: `x = D x ≤ z z° x ≤ z`. -/
theorem corefl_comp_lam {W : C} {D : W ⟶ W} (hD : D ≤ 𝟙 W) {R R' : W ⟶ X} (h : D ≫ R = D ≫ R') :
    D ≫ lam R = D ≫ lam R' :=
  have hS : ∀ U : W ⟶ X, (D ≫ lam U)° ≫ D ≫ lam U ≤ 𝟙 (P X) := fun U =>
    calc (D ≫ lam U)° ≫ D ≫ lam U = (lam U)° ≫ (D° ≫ D) ≫ lam U := by rw [recip_comp]; simp only [Category.assoc]
      _ ≤ (lam U)° ≫ 𝟙 W ≫ lam U :=
          comp_mono le_rfl (comp_mono (by rw [corefl_recip hD, corefl_comp_self hD]; exact hD) le_rfl)
      _ ≤ 𝟙 (P X) := by rw [Category.id_comp]; exact lam_simple U
  have hle : ∀ {U U' : W ⟶ X}, D ≫ U = D ≫ U' → D ≫ lam U ≤ D ≫ lam U' := fun {U U'} e =>
    calc D ≫ lam U = D ≫ D ≫ D ≫ lam U := by simp only [← Category.assoc, corefl_comp_self hD]
      _ = D ≫ 𝟙 W ≫ D° ≫ D ≫ lam U := by rw [Category.id_comp, corefl_recip hD]
      _ ≤ D ≫ (lam U' ≫ (lam U')°) ≫ D° ≫ D ≫ lam U := comp_mono le_rfl (comp_mono (lam_entire U') le_rfl)
      _ = (D ≫ lam U') ≫ (D ≫ lam U')° ≫ D ≫ lam U := by rw [recip_comp]; simp only [Category.assoc]
      _ ≤ (D ≫ lam U') ≫ 𝟙 (P X) := comp_mono le_rfl (recip_comp_le_id_of_mem (hS U') (hS U)
          (by simp only [Category.assoc, Λ_eps_eq]; exact e.symm))
      _ = D ≫ lam U' := Category.comp_id _
  le_antisymm (hle h) (hle h.symm)

open DistributiveAllegory in
/-- freyd `ran_Λ_junc_recip_inl` (B&dM Prop 9.1, companion p.222): on the range of `V₁`, disjoint from that of `V₂`
    (`V₂ V₁° = ⊥`), `Λ([V₁, V₂]°) = Λ(V₁°) P(i)`: the `V₂` arm is empty there, then `Λ(R i) = Λ(R) P(i)`. -/
theorem ran_lam_junc_recip_inl {S V : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) {V₁ : X ⟶ V} {V₂ : Y ⟶ V}
    (hd : V₂ ≫ V₁° = ⊥) :
    dom V₁° ≫ lam (junc i j V₁ V₂)° = dom V₁° ≫ lam V₁° ≫ powerRel (mem X) (mem S) i :=
  have hz : dom V₁° ≫ V₂° = ⊥ := le_bot_iff.1 <|
    calc dom V₁° ≫ V₂° ≤ (V₁° ≫ V₁°°) ≫ V₂° := comp_mono inf_le_right le_rfl
      _ = V₁° ≫ (V₂ ≫ V₁°)° := by simp only [recip_comp, recip_recip, Category.assoc]
      _ = ⊥ := by rw [hd, recip_bot, comp_bot]
  calc dom V₁° ≫ lam (junc i j V₁ V₂)° = dom V₁° ≫ lam (V₁° ≫ i ⊔ V₂° ≫ j) := by rw [junc_recip]
    _ = dom V₁° ≫ lam (V₁° ≫ i) := corefl_comp_lam inf_le_left <|
        calc dom V₁° ≫ (V₁° ≫ i ⊔ V₂° ≫ j) = dom V₁° ≫ V₁° ≫ i ⊔ dom V₁° ≫ V₂° ≫ j := comp_sup _ _ _
          _ = dom V₁° ≫ V₁° ≫ i ⊔ ⊥ := by rw [← Category.assoc (dom V₁°) V₂°, hz, bot_comp]
          _ = dom V₁° ≫ V₁° ≫ i := sup_bot_eq _
    _ = dom V₁° ≫ lam V₁° ≫ powerRel (mem X) (mem S) i := by
        rw [lam_comp_map h.inl_recip.ge (le_sup_left.trans_eq h.cover)]

open DistributiveAllegory in
/-- freyd `ran_Λ_junc_recip_inr`: `ran_lam_junc_recip_inl` at the swapped coproduct `(j, i)` (`junc_swap`). -/
theorem ran_lam_junc_recip_inr {S V : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) {V₁ : X ⟶ V} {V₂ : Y ⟶ V}
    (hd : V₁ ≫ V₂° = ⊥) :
    dom V₂° ≫ lam (junc i j V₁ V₂)° = dom V₂° ≫ lam V₂° ≫ powerRel (mem Y) (mem S) j :=
  calc dom V₂° ≫ lam (junc i j V₁ V₂)° = dom V₂° ≫ lam (junc j i V₂ V₁)° := by rw [junc_swap]
    _ = dom V₂° ≫ lam V₂° ≫ powerRel (mem Y) (mem S) j := ran_lam_junc_recip_inl h.swap hd

open DistributiveAllegory in
/-- freyd `powerRel_inl_est` (B&dM Prop 10.1, p.245): `P(i) est(Q₁ + Q₂) = est(Q₁) i`, an extremum of a set of left
    summands is a left summand. `P(i) = Λ(∋ i)` (7.5), dividing by the map `i` composes `i°`, `(Q₁ + Q₂ ⊔ 𝟙) i° =
    i° (Q₁ ⊔ 𝟙)` on the coproduct, then `i` simple takes the meet out and `i (i° A / ∋) = A / ∋` as `i i° = 𝟙`. -/
theorem powerRel_inl_est {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    powerRel (mem X) (mem S) i ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) = est Q₁ ≫ i :=
  have hE : 𝟙 X ≤ i ≫ i° := h.inl_recip.ge
  have hS : i° ≫ i ≤ 𝟙 S := le_sup_left.trans_eq h.cover
  calc powerRel (mem X) (mem S) i ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j))
      = lam (mem X ≫ i) ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) := by rw [powerRel_eq_existsImage hE hS]; rfl
    _ = mem X ≫ i ⊓ ((junc i j (Q₁ ≫ i) (Q₂ ≫ j) ⊔ 𝟙 S) / mem X ≫ i)° := Λ_comp_est _ _
    _ = mem X ≫ i ⊓ ((junc i j (Q₁ ≫ i) (Q₂ ≫ j) ⊔ 𝟙 S) ≫ i° / mem X)° := by
        rw [DivisionAllegory.rdiv_comp, DivisionAllegory.rdiv_map hE hS]
    _ = mem X ≫ i ⊓ (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X)° := by
        rw [sup_comp, junc_comp, Category.assoc, Category.assoc, h.inl_recip, h.inr_inl, Category.comp_id, comp_bot,
          junc, comp_bot, sup_bot_eq, Category.id_comp, comp_sup, Category.comp_id]
    _ = (mem X ⊓ (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X)° ≫ i°) ≫ i := (inf_comp_simple hS _ _).symm
    _ = (mem X ⊓ (i ≫ (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X))°) ≫ i := by rw [recip_comp]
    _ = (mem X ⊓ ((Q₁ ⊔ 𝟙 X) / mem X)°) ≫ i := by
        rw [le_antisymm ((DivisionAllegory.comp_rdiv_le _ _ _).trans_eq (by rw [← Category.assoc, h.inl_recip,
          Category.id_comp])) (calc (Q₁ ⊔ 𝟙 X) / mem X
              = i ≫ i° ≫ ((Q₁ ⊔ 𝟙 X) / mem X) := by rw [← Category.assoc, h.inl_recip, Category.id_comp]
            _ ≤ i ≫ (i° ≫ (Q₁ ⊔ 𝟙 X) / mem X) :=
              comp_mono le_rfl (DivisionAllegory.comp_rdiv_le _ _ _))]
    _ = est Q₁ ≫ i := rfl

open DistributiveAllegory in
/-- freyd `powerRel_inr_est`: `powerRel_inl_est` at the swapped coproduct `(j, i)` (`junc_swap`). -/
theorem powerRel_inr_est {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    powerRel (mem Y) (mem S) j ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) = est Q₂ ≫ j :=
  calc powerRel (mem Y) (mem S) j ≫ est (junc i j (Q₁ ≫ i) (Q₂ ≫ j))
      = powerRel (mem Y) (mem S) j ≫ est (junc j i (Q₂ ≫ j) (Q₁ ≫ i)) := by rw [junc_swap]
    _ = est Q₂ ≫ j := powerRel_inl_est h.swap Q₂ Q₁

open DistributiveAllegory DivisionAllegory in
/-- freyd `powerRel_inl_thinRel` (B&dM Ex 9.5, companion `dp-disjoint`, p.222): `P(i) thin(Q₁ + Q₂) = thin(Q₁) P(i)`.
    `P(i) = Λ(∋ i)` is a map with `P(i) ∋ = ∋ i`. `≥`: `P(i)° thin(Q₁) P(i) ≤ thin(Q₁ + Q₂)` by the counits of the two
    divisions of `thin` and `i° Q₁° i ≤ (Q₁ + Q₂)°`. `≤`: `X = P(i) thin(Q₁ + Q₂)` is `X dom X°` with `dom X° ≤ P(i° i) =
    P(i°) P(i)` (modular law), and `X P(i°) ≤ thin(Q₁)`, as `i (Q₁ + Q₂)° i° = Q₁°`. -/
theorem powerRel_inl_thin {S : C} {i : X ⟶ S} {j : Y ⟶ S} (h : IsCoproduct i j) (Q₁ : X ⟶ X) (Q₂ : Y ⟶ Y) :
    powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) =
      thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i :=
  have hf : powerRel (mem X) (mem S) i = lam (mem X ≫ i) :=
    powerRel_eq_existsImage h.inl_recip.ge (le_sup_left.trans_eq h.cover)
  have hfE : 𝟙 (P X) ≤ powerRel (mem X) (mem S) i ≫ (powerRel (mem X) (mem S) i)° := by rw [hf]; exact lam_entire _
  have hfS : (powerRel (mem X) (mem S) i)° ≫ powerRel (mem X) (mem S) i ≤ 𝟙 (P S) := by rw [hf]; exact lam_simple _
  have hfn : powerRel (mem X) (mem S) i ≫ mem S = mem X ≫ i := by rw [hf]; exact Λ_eps_eq _
  have hQ : i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ i° = Q₁° :=
    calc i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ i° = i ≫ ((i° ≫ Q₁°) ≫ i ⊔ (j° ≫ Q₂°) ≫ j) ≫ i° := by
          rw [junc_recip, recip_comp, recip_comp]
      _ = (i ≫ i°) ≫ Q₁° ≫ (i ≫ i°) ⊔ (i ≫ j°) ≫ Q₂° ≫ (j ≫ i°) := by simp only [sup_comp, comp_sup, Category.assoc]
      _ = Q₁° := by rw [h.inl_recip, h.inl_inr, h.inr_inl, Category.id_comp, Category.comp_id, bot_comp, sup_bot_eq]
  have hge : thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i ≤
      powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) :=
    (galois_map_comp hfE hfS).le_u <| le_inf ((galois_rdiv (mem S)).le_u <|
      calc ((powerRel (mem X) (mem S) i)° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i) ≫ mem S
          = (powerRel (mem X) (mem S) i)° ≫ (thin (mem X) Q₁ ≫ mem X) ≫ i := by simp only [Category.assoc, hfn]
        _ ≤ (powerRel (mem X) (mem S) i)° ≫ mem X ≫ i := comp_mono le_rfl (comp_mono (thin_comp_le _ _) le_rfl)
        _ = ((powerRel (mem X) (mem S) i)° ≫ powerRel (mem X) (mem S) i) ≫ mem S := by rw [Category.assoc, hfn]
        _ ≤ 𝟙 (P S) ≫ mem S := comp_mono hfS le_rfl
        _ = mem S := Category.id_comp _)
      ((galois_ldiv (mem S)°).le_u <|
      calc (mem S)° ≫ (powerRel (mem X) (mem S) i)° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i
          = i° ≫ ((mem X)° ≫ thin (mem X) Q₁) ≫ powerRel (mem X) (mem S) i := by
            rw [← Category.assoc, ← recip_comp, hfn, recip_comp]; simp only [Category.assoc]
        _ ≤ i° ≫ (Q₁° ≫ (mem X)°) ≫ powerRel (mem X) (mem S) i :=
            comp_mono le_rfl (comp_mono (recip_comp_thin_le _ _) le_rfl)
        _ = (i° ≫ Q₁°) ≫ (mem X)° ≫ powerRel (mem X) (mem S) i := by simp only [Category.assoc]
        _ ≤ (i° ≫ Q₁°) ≫ i ≫ (mem S)° := comp_mono le_rfl (recip_comp_powerRel_le _)
        _ = ((i° ≫ Q₁°) ≫ i) ≫ (mem S)° := (Category.assoc _ _ _).symm
        _ ≤ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ (mem S)° := comp_mono (by rw [junc_recip, recip_comp]; exact le_sup_left) le_rfl)
  have hX : powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) =
      (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫
        dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° :=
    calc powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))
        = (dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫
            (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))°)° := by
          rw [dom_comp_self, recip_recip]
      _ = _ := by rw [recip_comp, recip_recip, corefl_recip (show dom _ ≤ 𝟙 _ from inf_le_left)]
  have hTn : dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫ mem S ≤
      mem S ≫ i° ≫ i :=
    calc dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫ mem S
        ≤ ((powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫ mem X) ≫ i ⊓ mem S :=
          le_inf (calc _ ≤ ((powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫
                  (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))°°) ≫ mem S :=
                comp_mono inf_le_right le_rfl
              _ = (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫
                  powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ mem S := by
                simp only [recip_recip, Category.assoc]
              _ ≤ (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫
                  powerRel (mem X) (mem S) i ≫ mem S := comp_mono le_rfl (comp_mono le_rfl (thin_comp_le _ _))
              _ = _ := by rw [hfn, Category.assoc])
            ((comp_mono inf_le_left le_rfl).trans (Category.id_comp _).le)
      _ ≤ ((powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫ mem X ⊓ mem S ≫ i°) ≫ i :=
          modular _ _ _
      _ ≤ (mem S ≫ i°) ≫ i := comp_mono inf_le_right le_rfl
      _ = mem S ≫ i° ≫ i := Category.assoc _ _ _
  have hT : dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≤
      powerRel (mem S) (mem X) i° ≫ powerRel (mem X) (mem S) i := by
    rw [powerRel_comp]
    exact le_powerRel_iff.2 ⟨hTn, calc
      (mem S)° ≫ dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))°
          = (dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° ≫ mem S)° := by
            rw [recip_comp _ (mem S), corefl_recip (show dom _ ≤ 𝟙 _ from inf_le_left)]
        _ ≤ (mem S ≫ i° ≫ i)° := recip_mono hTn
        _ = (i° ≫ i) ≫ (mem S)° := by rw [recip_comp, recip_comp, recip_recip]⟩
  have hXG : (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫
      powerRel (mem S) (mem X) i° ≤ thin (mem X) Q₁ :=
    le_inf ((galois_rdiv (mem X)).le_u <|
      calc ((powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫
            powerRel (mem S) (mem X) i°) ≫ mem X
          = powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
            powerRel (mem S) (mem X) i° ≫ mem X := by simp only [Category.assoc]
        _ ≤ powerRel (mem X) (mem S) i ≫ (thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ mem S) ≫ i° := by
            simpa only [Category.assoc] using comp_mono (le_refl (powerRel (mem X) (mem S) i))
              (comp_mono (le_refl (thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))) (powerRel_comp_le_comp i°))
        _ ≤ powerRel (mem X) (mem S) i ≫ mem S ≫ i° := comp_mono le_rfl (comp_mono (thin_comp_le _ _) le_rfl)
        _ = mem X ≫ i ≫ i° := by rw [← Category.assoc, hfn, Category.assoc]
        _ = mem X := by rw [h.inl_recip, Category.comp_id])
    ((galois_ldiv (mem X)°).le_u <|
      calc (mem X)° ≫ (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫
            powerRel (mem S) (mem X) i°
          = ((mem X)° ≫ powerRel (mem X) (mem S) i) ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
            powerRel (mem S) (mem X) i° := by simp only [Category.assoc]
        _ ≤ (i ≫ (mem S)°) ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ powerRel (mem S) (mem X) i° :=
            comp_mono (recip_comp_powerRel_le _) le_rfl
        _ = i ≫ ((mem S)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫ powerRel (mem S) (mem X) i° := by
            simp only [Category.assoc]
        _ ≤ i ≫ ((junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ (mem S)°) ≫ powerRel (mem S) (mem X) i° :=
            comp_mono le_rfl (comp_mono (recip_comp_thin_le _ _) le_rfl)
        _ = i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ (mem S)° ≫ powerRel (mem S) (mem X) i° := by simp only [Category.assoc]
        _ ≤ i ≫ (junc i j (Q₁ ≫ i) (Q₂ ≫ j))° ≫ i° ≫ (mem X)° :=
            comp_mono le_rfl (comp_mono le_rfl (recip_comp_powerRel_le _))
        _ = Q₁° ≫ (mem X)° := by rw [← Category.assoc, ← Category.assoc, Category.assoc i, hQ])
  le_antisymm
    (calc powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))
        = (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫
            dom (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)))° := hX
      _ ≤ (powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫
            powerRel (mem S) (mem X) i° ≫ powerRel (mem X) (mem S) i := comp_mono le_rfl hT
      _ = ((powerRel (mem X) (mem S) i ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) ≫
            powerRel (mem S) (mem X) i°) ≫ powerRel (mem X) (mem S) i := (Category.assoc _ _ _).symm
      _ ≤ thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i := comp_mono hXG le_rfl)
    hge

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
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by
        rw [← Category.assoc (dom V₁°), ran_lam_junc_recip_inl h hd]; simp only [Category.assoc]
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem S) i ≫
        powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by
        rw [← Category.assoc (powerRel (mem X) (mem S) i), powerRel_inl_thin h, Category.assoc]
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) (i ≫ junc i j U₁ U₂) ≫ est R := by
        rw [← Category.assoc (powerRel (mem X) (mem S) i), powerRel_comp]
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R := by rw [inl_junc h]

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
          powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R :=
        eq_dom_comp_junc_of_le h (K := junc i j U₁ U₂) <|
          calc lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
                powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R
              ≤ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
                powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ mem B :=
                comp_mono le_rfl (comp_mono le_rfl (comp_mono le_rfl (est_le_eps R)))
            _ ≤ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫ mem S ≫ junc i j U₁ U₂ :=
                comp_mono le_rfl (comp_mono le_rfl (powerRel_comp_le_comp _))
            _ ≤ lam (junc i j V₁ V₂)° ≫ mem S ≫ junc i j U₁ U₂ := by
                simpa only [Category.assoc] using comp_mono (le_refl (lam (junc i j V₁ V₂)°))
                  (comp_mono (thin_comp_le (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j))) (le_refl (junc i j U₁ U₂)))
            _ = (junc i j V₁ V₂)° ≫ junc i j U₁ U₂ := by rw [← Category.assoc, Λ_eps_eq]
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam (junc i j V₁ V₂)° ≫ thin (mem S) (junc i j (Q₁ ≫ i) (Q₂ ≫ j)) ≫
          powerRel (mem S) (mem B) (junc i j U₁ U₂) ≫ est R := by rw [dp_disjoint_branch h U₁ U₂ Q₁ Q₂ R hd]
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam (junc j i V₂ V₁)° ≫ thin (mem S) (junc j i (Q₂ ≫ j) (Q₁ ≫ i)) ≫
          powerRel (mem S) (mem B) (junc j i U₂ U₁) ≫ est R := by
        rw [junc_swap V₂ V₁, junc_swap (Q₂ ≫ j) (Q₁ ≫ i), junc_swap U₂ U₁]
    _ = dom V₁° ≫ lam V₁° ≫ thin (mem X) Q₁ ≫ powerRel (mem X) (mem B) U₁ ≫ est R ⊔
        dom V₂° ≫ lam V₂° ≫ thin (mem Y) Q₂ ≫ powerRel (mem Y) (mem B) U₂ ≫ est R := by
        rw [dp_disjoint_branch h.swap U₂ U₁ Q₂ Q₁ R hd']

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
  lam_up {_ _ R f} hE hS := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; funext a b; exact propext ⟨fun ⟨s, hs, hb⟩ => by simp only [Rel.graph] at hs; subst hs; exact hb, fun h => ⟨_, rfl, h⟩⟩
    · funext a s
      refine propext ⟨fun hf => Set.ext fun b => ?_, fun hs => ?_⟩
      · rw [← h]; exact ⟨fun hb => ⟨s, hf, hb⟩, fun ⟨s', hf', hb⟩ => (hS s' s ⟨a, hf', hf⟩) ▸ hb⟩
      · have hs : s = {b | R a b} := hs
        obtain ⟨s', hf', -⟩ := hE a a rfl
        have : s' = s := Set.ext fun b => by
          rw [hs, Set.mem_ofPred_eq, ← h]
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
theorem RelObj.comp_def {X Y Z : RelObj.{u}} (R : X ⟶ Y) (S : Y ⟶ Z) : R ≫ S = Relation.Comp R S := rfl

open Allegory in
theorem RelObj.recip_def {X Y : RelObj.{u}} (R : X ⟶ Y) : R° = flip R := rfl

theorem RelObj.id_def (X : RelObj.{u}) : 𝟙 X = @Eq X.carrier := rfl

/-! ### The derived laws on the root `Rel α β`: the domain `𝓓 R = 𝟙 ∩ R R°` (Freyd §2.13)
  `𝓓 R ≤ 𝟙` and `𝓓 R ≤ R R°` are `inf_le_left`, `inf_le_right`; monotonicity is `galois_dom_top.monotone_l`. -/

-- declares into `Rel.Core.Rel`, beside the pointwise laws these replace: the project namespace `Rel`, then the type's
set_option linter.dupNamespace false

namespace Rel
variable {α β γ δ : Type u}
open scoped Rel.Core.Rel

-- notation, not a def: each law then states the body `Rel.Prog.dom` unfolds to, so it applies to `dom R` as it stands
local notation:max "𝓓" R:max => (𝟙 _ ⊓ R ≫ R°)

/-- `𝓓 (R S) ⊑ 𝓓 R` -/
theorem dom_comp_le (R : Rel α β) (S : Rel β γ) : 𝓓 (R ≫ S) ≤ 𝓓 R :=
  Allegory.dom_comp_le (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S

/-- `𝓓 R R = R` -/
theorem dom_comp_self (R : Rel α β) : 𝓓 R ≫ R = R :=
  Allegory.dom_comp_self (C := RelObj) (X := .of α) (Y := .of β) R

/-- `R (S ⊓ T) ⊑ R S ⊓ R T` -/
theorem comp_inf_le (R : Rel α β) (S T : Rel β γ) : R ≫ (S ⊓ T) ≤ (R ≫ S) ⊓ (R ≫ T) :=
  Allegory.comp_inf_le (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S T

/-- `R ⊑ S ⟹ 𝓓 R ⊑ 𝓓 S` -/
theorem dom_mono {R S : Rel α β} (h : R ≤ S) : 𝓓 R ≤ 𝓓 S :=
  Allegory.dom_mono (C := RelObj) (X := .of α) (Y := .of β) h

/-- Locality: `𝓓 (R 𝓓 S) = 𝓓 (R S)` -/
theorem dom_comp_dom (R : Rel α β) (S : Rel β γ) : 𝓓 (R ≫ 𝓓 S) = 𝓓 (R ≫ S) :=
  Allegory.dom_comp_dom (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S

/-- `𝓓 R S ⊑ S 𝓓 (S° R)` -/
theorem dom_comp_le_comp_dom (R : Rel α β) (S : Rel α γ) : 𝓓 R ≫ S ≤ S ≫ 𝓓 (S° ≫ R) :=
  Allegory.dom_comp_le_comp_dom (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S

/-- `R° R ⊑ 𝟙`, `𝓓 (R S) = 𝟙` ⟹ `R ⊑ R 𝓓 S` -/
theorem le_comp_dom {R : Rel α β} (S : Rel β γ) (hs : R° ≫ R ≤ 𝟙 _) (h : 𝓓 (R ≫ S) = 𝟙 _) : R ≤ R ≫ 𝓓 S :=
  Allegory.le_comp_dom (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) S hs h

/-- `S° R ⊑ R T ⟹ 𝓓 R S ⊑ S 𝓓 R` -/
theorem dom_comp_le_comp_dom_of {R : Rel α β} {S : Rel α α} {T : Rel β β} (h : S° ≫ R ≤ R ≫ T) :
    𝓓 R ≫ S ≤ S ≫ 𝓓 R :=
  Allegory.dom_comp_le_comp_dom_of (C := RelObj) (X := .of α) (Y := .of β) h

/-- `P ⊑ 𝟙`, `S° = S`, `P S ⊑ S P` ⟹ `P S = S P` -/
theorem corefl_comp_eq_of_le {P S : Rel α α} (hP : P ≤ 𝟙 _) (hS : S° = S) (h : P ≫ S ≤ S ≫ P) : P ≫ S = S ≫ P :=
  Allegory.corefl_comp_eq_of_le (C := RelObj) (X := .of α) hP hS h

/-- `A, B ⊑ 𝟙` commuting with `S` ⟹ `(A ⊓ B) S ⊑ S (A ⊓ B)` -/
theorem corefl_inf_comp_le {A B : Rel α α} {S : Rel α α} (hA : A ≤ 𝟙 _) (hB : B ≤ 𝟙 _) (hAS : A ≫ S ≤ S ≫ A)
    (hBS : B ≫ S ≤ S ≫ B) : (A ⊓ B) ≫ S ≤ S ≫ (A ⊓ B) :=
  Allegory.corefl_inf_comp_le (C := RelObj) (X := .of α) hA hB hAS hBS

/-- `T m ⊑ m ⟹ (A / m) T ⊑ A / m` -/
theorem rdiv_comp_le {A : Rel α γ} {m : Rel β γ} {T : Rel β β} (h : T ≫ m ≤ m) : (A / m) ≫ T ≤ A / m :=
  DivisionAllegory.rdiv_comp_le (C := RelObj) (V := .of α) (Y := .of β) (Z := .of γ) h

/-- An `R` above `𝟙` is entire: `𝟙 ⊑ R ⟹ 𝓓 R = 𝟙` -/
theorem dom_eq_id_of_id_le {R : Rel α α} (h : 𝟙 α ≤ R) : 𝓓 R = 𝟙 α :=
  Allegory.dom_eq_id_of_id_le (C := RelObj) (X := .of α) h

/-- The modular law in its second form: `R S ⊓ T ≤ R (S ⊓ R° T)` -/
theorem modular' (R : Rel α β) (S : Rel β γ) (T : Rel α γ) : (R ≫ S) ⊓ T ≤ R ≫ (S ⊓ (R° ≫ T)) :=
  Allegory.modular' (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S T

/-- `W ≤ ⊤ (𝟙 ⊓ ⊤ W)` -/
theorem le_top_ran (W : Rel α β) : W ≤ (⊤ : Rel α β) ≫ (𝟙 β ⊓ (⊤ : Rel β α) ≫ W) :=
  Allegory.le_top_ran (C := RelObj) (X := .of α) (Y := .of β) W

/-- A coreflexive `Q` with `⊤ ≤ ⊤ Q` is `𝟙` -/
theorem id_le_of_top_le {Q : Rel β β} (hQ : Q ≤ 𝟙 β) (h : (⊤ : Rel β β) ≤ ⊤ ≫ Q) : 𝟙 β ≤ Q :=
  Allegory.id_le_of_top_le (C := RelObj) (Y := .of β) hQ h

/-- Right adjoints compose: `X / (S₁ S₂) = (X / S₂) / S₁` -/
theorem rdiv_comp (X : Rel α δ) (S₁ : Rel β γ) (S₂ : Rel γ δ) : X / S₁ ≫ S₂ = X / S₂ / S₁ :=
  DivisionAllegory.rdiv_comp (C := RelObj) (V := .of α) (X := .of β) (Y := .of γ) (Z := .of δ) X S₁ S₂

/-- `R° L ≤ S°` for any `L ≤ (S / R)°` -/
theorem recip_comp_le_recip {R : Rel α β} {S : Rel γ β} {L : Rel α γ} (h : L ≤ (S / R)°) : R° ≫ L ≤ S° :=
  DivisionAllegory.recip_comp_le_recip (C := RelObj) (X := .of α) (Y := .of β) (W := .of γ) h

/-- `(S₁ S₂) \ X = S₂ \ (S₁ \ X)` -/
theorem ldiv_comp (S₁ : Rel α β) (S₂ : Rel β γ) (X : Rel α δ) : S₁ ≫ S₂ \ X = (S₂) \ (S₁ \ X) :=
  DivisionAllegory.ldiv_comp (C := RelObj) (V := .of α) (X := .of β) (Y := .of γ) (Z := .of δ) S₁ S₂ X

/-! ### The distributive laws and the coproduct `[R,S]` on the root `Rel α β` (Freyd §2.2, B&dM 5.9) -/

theorem comp_union (R : Rel α β) (S T : Rel β γ) : R ≫ (S ⊔ T) = (R ≫ S) ⊔ (R ≫ T) :=
  DistributiveAllegory.comp_sup (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S T

theorem union_comp (R S : Rel α β) (T : Rel β γ) : (R ⊔ S) ≫ T = (R ≫ T) ⊔ (S ≫ T) :=
  DistributiveAllegory.sup_comp (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S T

theorem comp_zero (R : Rel α β) : R ≫ (⊥ : Rel β γ) = ⊥ :=
  DistributiveAllegory.comp_bot (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R

theorem zero_comp (R : Rel β γ) : (⊥ : Rel α β) ≫ R = ⊥ :=
  DistributiveAllegory.bot_comp (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R

theorem recip_union (R S : Rel α β) : (R ⊔ S)° = R° ⊔ S° :=
  DistributiveAllegory.recip_sup (C := RelObj) (X := .of α) (Y := .of β) R S

/-- `R / S` turns joins in `S` into meets. -/
theorem rdiv_union (X : Rel α γ) (S S' : Rel β γ) : X / (S ⊔ S') = X / S ⊓ X / S' :=
  DivisionAllegory.rdiv_sup (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) X S S'

/-- `inl`, `inr` are the injections of the coproduct `α ⊕ β`. -/
theorem isCoproduct :
    DistributiveAllegory.IsCoproduct (C := RelObj) (X := .of α) (Y := .of β) (S := .of (α ⊕ β)) inl inr where
  inl_recip := ext fun _ _ => ⟨fun ⟨_, h, h'⟩ => Sum.inl.inj (h.symm.trans h'), fun h => h ▸ ⟨_, rfl, rfl⟩⟩
  inr_recip := ext fun _ _ => ⟨fun ⟨_, h, h'⟩ => Sum.inr.inj (h.symm.trans h'), fun h => h ▸ ⟨_, rfl, rfl⟩⟩
  inl_inr := ext fun _ _ => ⟨fun ⟨_, h, h'⟩ => Sum.inl_ne_inr (h.symm.trans h'), False.elim⟩
  cover := inl_inr_union

/-- `π₁`, `π₂` tabulate `⊤ : α ⟶ β`: `α × β` is their product. -/
theorem isProduct :
    Allegory.Tabulates (C := RelObj) (X := .of α) (Y := .of β) (T := .of (α × β)) (graph Prod.fst) (graph Prod.snd) ⊤ where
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
      (graph Prod.fst) (graph Prod.snd) R S :=
  ext fun _ _ => ⟨fun ⟨r, s⟩ => ⟨⟨_, r, rfl⟩, _, s, rfl⟩, fun ⟨⟨_, r, h1⟩, _, s, h2⟩ => ⟨h1 ▸ r, h2 ▸ s⟩⟩

/-- `X ⟨R,S⟩ ⊑ ⟨X R, X S⟩` (B&dM p.93, first step of (8.3.2c)): `comp_pair_le` at `isProduct`. -/
theorem comp_rpair_le (X : Rel δ γ) (R : Rel γ α) (S : Rel γ β) : X ≫ rpair R S ≤ rpair (X ≫ R) (X ≫ S) := by
  rw [rpair_eq_pair, rpair_eq_pair]; exact Allegory.comp_pair_le (C := RelObj) X R S

/-- A simple `X` distributes over `⟨R,S⟩`: `simple_comp_pair` at `isProduct`. -/
theorem simple_comp_rpair {X : Rel δ γ} (hX : X° ≫ X ≤ 𝟙 γ) (R : Rel γ α) (S : Rel γ β) :
    X ≫ rpair R S = rpair (X ≫ R) (X ≫ S) := by
  rw [rpair_eq_pair, rpair_eq_pair]; exact Allegory.simple_comp_pair (C := RelObj) hX R S

/-- `⟨R,S⟩` of simple `R`, `S` is simple: `pair_simple` at `isProduct`. -/
theorem rpair_simple {R : Rel γ α} {S : Rel γ β} (hR : R° ≫ R ≤ 𝟙 α) (hS : S° ≫ S ≤ 𝟙 β) :
    (rpair R S)° ≫ rpair R S ≤ 𝟙 (α × β) := by
  rw [rpair_eq_pair]; exact Allegory.pair_simple (C := RelObj) isProduct hR hS

/-- `⟨R,S⟩ π₁ = R` for an entire `S`: `pair_outl` at `isProduct`, where `dom S = 𝟙`. -/
theorem rpair_fst {R : Rel γ α} {S : Rel γ β} (hS : 𝟙 γ ≤ S ≫ S°) : rpair R S ≫ graph Prod.fst = R := by
  rw [rpair_eq_pair]
  exact (Allegory.pair_outl (C := RelObj) isProduct R S).trans ((congrArg (Relation.Comp · R) (inf_of_le_left hS)).trans Relation.eq_comp)

/-- `⟨R,S⟩ π₂ = S` for an entire `R`: `pair_outr` at `isProduct`, where `dom R = 𝟙`. -/
theorem rpair_snd {R : Rel γ α} {S : Rel γ β} (hR : 𝟙 γ ≤ R ≫ R°) : rpair R S ≫ graph Prod.snd = S := by
  rw [rpair_eq_pair]
  exact (Allegory.pair_outr (C := RelObj) isProduct R S).trans ((congrArg (Relation.Comp · S) (inf_of_le_left hR)).trans Relation.eq_comp)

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


/-- `Λ(U R ⊔ S) est(Q) = U R ⊔ V S` over a coreflexive partition: `PowerAllegory.lam_sup_comp_est` at `RelObj`. -/
theorem lam_sup_comp_est {R S : Rel α β} {U V : Rel α α} (Q : Rel β β) (hR : R° ≫ R ≤ 𝟙 β) (hS : S° ≫ S ≤ 𝟙 β)
    (hb : S° ≫ R ≤ (Q ⊔ 𝟙 β)°) (hs : (S° ≫ R) ⊓ (Q ⊔ 𝟙 β) = ⊥) (hRe : 𝟙 α ≤ R ≫ R°) (hUV : U ⊔ V = 𝟙 α)
    (hUV' : U ⊓ V = ⊥) :
    Relation.Comp (PowerAllegory.lam (C := RelObj) (X := .of α) (Y := .of β) (Relation.Comp U R ⊔ S))
      (PowerAllegory.est (C := RelObj) (Y := .of β) Q) = Relation.Comp U R ⊔ Relation.Comp V S :=
  PowerAllegory.lam_sup_comp_est (C := RelObj) Q hR hS hb hs hRe hUV hUV'
/-- A one-point type is the unit: `⊤ ≤ 𝟙` as its points are equal, `⊤` entire as it has one. -/
theorem unitObj : Allegory.UnitObj (C := RelObj) (.of PUnit) where
  top_le_id a b _ := Subsingleton.elim a b
  top_entire _ := inf_of_le_left fun _ _ h => ⟨PUnit.unit, trivial, h ▸ trivial⟩

/-- `⟨R,S⟩ (T × U) = ⟨R T, S U⟩` (B&dM (5.3)), the dual of `sumMap_junc`: absorption at `isProduct`, through the
    middle product `δ × β`. -/
theorem rpair_rprodMap {ε : Type u} (R : Rel γ α) (S : Rel γ β) (T : Rel α δ) (U : Rel β ε) :
    rpair R S ≫ rprodMap T U = rpair (R ≫ T) (S ≫ U) := by
  rw [← rpair_comp_eq_rprodMap, rpair_eq_pair, rpair_eq_pair, rpair_eq_pair]
  exact Allegory.pair_comp_prod (C := RelObj) isProduct isProduct (isProduct (α := δ) (β := β)) R S T U

/-- `inl [R,S] = R`. -/
theorem inl_junc (R : Rel α γ) (S : Rel β γ) : inl ≫ junc R S = R :=
  DistributiveAllegory.inl_junc (C := RelObj) (Z := .of γ) isCoproduct R S

/-- `inr [R,S] = S`. -/
theorem inr_junc (R : Rel α γ) (S : Rel β γ) : inr ≫ junc R S = S :=
  DistributiveAllegory.inr_junc (C := RelObj) (Z := .of γ) isCoproduct R S

/-- `[R,S] T = [R T, S T]`. -/
theorem junc_comp (R : Rel α γ) (S : Rel β γ) (T : Rel γ δ) : junc R S ≫ T = junc (R ≫ T) (S ≫ T) :=
  DistributiveAllegory.junc_comp (C := RelObj) (S := .of (α ⊕ β)) (Z := .of γ) (W := .of δ) (i := inl) (j := inr) R S T

/-- `(R + S) [T,U] = [R T, S U]`, `R + S` the sum map `[R inl, S inr]`. -/
theorem sumMap_junc {ε : Type u} (R : Rel α γ) (S : Rel β δ) (T : Rel γ ε) (U : Rel δ ε) :
    junc (R ≫ inl) (S ≫ inr) ≫ junc T U = junc (R ≫ T) (S ≫ U) :=
  DistributiveAllegory.sumMap_junc (C := RelObj) (S := .of (α ⊕ β)) (Z := .of ε) (i := inl) (j := inr) isCoproduct
    R S T U

theorem junc_sumMap_recip (R : Rel α γ) (S : Rel β δ) :
    (junc (R ≫ inl) (S ≫ inr))° = junc (R° ≫ inl) (S° ≫ inr) :=
  DistributiveAllegory.junc_sumMap_recip (C := RelObj) (S := .of (α ⊕ β)) (S' := .of (γ ⊕ δ)) (i := inl) (j := inr)
    (i' := inl) (j' := inr) R S

theorem junc_eta (T : Rel (α ⊕ β) γ) : junc (inl ≫ T) (inr ≫ T) = T :=
  DistributiveAllegory.junc_eta (C := RelObj) (X := .of α) (Y := .of β) (S := .of (α ⊕ β)) (Z := .of γ) isCoproduct T

/-- `[R, S] = [R', S'] ↔ R = R' ∧ S = S'`. -/
theorem junc_inj {R R' : Rel α γ} {S S' : Rel β γ} : junc R S = junc R' S' ↔ R = R' ∧ S = S' :=
  DistributiveAllegory.junc_inj (C := RelObj) (X := .of α) (Y := .of β) (S := .of (α ⊕ β)) (Z := .of γ) isCoproduct

theorem junc_recip (R : Rel α γ) (S : Rel β γ) : (junc R S)° = (R° ≫ inl) ⊔ (S° ≫ inr) :=
  DistributiveAllegory.junc_recip (C := RelObj) (S := .of (α ⊕ β)) (Z := .of γ) (i := inl) (j := inr) R S

@[gcongr] theorem junc_mono {R R' : Rel α γ} {S S' : Rel β γ} (hR : R ≤ R') (hS : S ≤ S') : junc R S ≤ junc R' S' :=
  DistributiveAllegory.junc_mono (C := RelObj) (S := .of (α ⊕ β)) (Z := .of γ) (i := inl) (j := inr) hR hS

/-- `[R ∪ R', S ∪ S'] = [R, S] ∪ [R', S']`: the coproduct of relations keeps joins. -/
theorem junc_sup (R R' : Rel α γ) (S S' : Rel β γ) : junc (R ⊔ R') (S ⊔ S') = junc R S ⊔ junc R' S' :=
  DistributiveAllegory.junc_sup (C := RelObj) (S := .of (α ⊕ β)) (Z := .of γ) (i := inl) (j := inr) R R' S S'

/-- `(· f) ⊣ (· f°)` for a map `f` -/
theorem galois_comp_map {f : Rel α β} (hE : 𝟙 α ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 β) :
    GaloisConnection (α := Rel γ α) (β := Rel γ β) (· ≫ f) (· ≫ f°) :=
  Allegory.galois_comp_map (C := RelObj) (X := .of γ) (Y := .of α) (Z := .of β) hE hS

/-- `(f° ·) ⊣ (f ·)` for a map `f` -/
theorem galois_map_comp {f : Rel α β} (hE : 𝟙 α ≤ f ≫ f°) (hS : f° ≫ f ≤ 𝟙 β) :
    GaloisConnection (α := Rel α γ) (β := Rel β γ) (f° ≫ ·) (f ≫ ·) :=
  Allegory.galois_map_comp (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) hE hS

/-- A coreflexive is its own converse: `C° = C` -/
theorem corefl_recip (P : α → Prop) : flip (corefl P) = corefl P :=
  Allegory.corefl_recip (C := RelObj) (X := .of α) fun _ _ h => h.1

/-- A coreflexive is idempotent: `C C = C` -/
theorem corefl_comp_self (P : α → Prop) : Relation.Comp (corefl P) (corefl P) = corefl P :=
  Allegory.corefl_comp_self (C := RelObj) (X := .of α) fun _ _ h => h.1

/-- `C (C R) = C R`, the idempotence a right-associated chain meets (`⊤(A,X) X.U` reads `X`'s universe twice) -/
theorem corefl_comp_self_assoc (P : α → Prop) (R : Rel α β) :
    Relation.Comp (corefl P) (Relation.Comp (corefl P) R) = Relation.Comp (corefl P) R :=
  calc _ = Relation.Comp (Relation.Comp (corefl P) (corefl P)) R := Relation.comp_assoc.symm
    _ = Relation.Comp (corefl P) R := by rw [corefl_comp_self]

/-- `ran(⊤ C) = C` from an inhabited `γ`: an object's universe def `X.U`, read as `ran(⊤(1,X))`, means `X.U` -/
theorem ran_top_corefl [Nonempty γ] (P : α → Prop) :
    (@Eq α ⊓ Relation.Comp (corefl P) (Relation.Comp (flip (⊤ : Rel γ α)) (Relation.Comp (⊤ : Rel γ α) (corefl P)))) =
      corefl P :=
  calc _ = @Eq α ⊓ Relation.Comp (corefl P) (Relation.Comp (Relation.Comp (flip (⊤ : Rel γ α)) ⊤) (corefl P)) := by
        rw [Relation.comp_assoc]
    _ = corefl P := Allegory.id_inf_corefl_comp (C := RelObj) (X := .of α) (fun _ _ h => h.1)
        fun _ _ h => h ▸ ⟨Classical.arbitrary γ, trivial, trivial⟩

end Rel
end Rel.Core
