module

public import Rel.Core.Cat
public import Rel.Core.Div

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

/-- A division allegory (B&dM 4.5): `(· ≫ S) ⊣ (· / S)` and `(R ≫ ·) ⊣ (R \\ ·)`. -/
class DivisionAllegory (C : Type u) [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] extends Allegory C where
  rdiv {X Y Z : C} : (X ⟶ Z) → (Y ⟶ Z) → (X ⟶ Y)
  ldiv {X Y Z : C} : (X ⟶ Y) → (X ⟶ Z) → (Y ⟶ Z)
  galois_rdiv {X Y Z : C} (S : Y ⟶ Z) : GaloisConnection (fun R : X ⟶ Y => R ≫ S) (rdiv · S)
  galois_ldiv {X Y Z : C} (R : X ⟶ Y) : GaloisConnection (fun S : Y ⟶ Z => R ≫ S) (ldiv R)

/-- A power allegory (B&dM 4.6): a power object `P Y` with membership `∋ : P Y ⟶ Y`, and the power transpose `Λ R`, the
    one map `f` (entire `𝟙 ≤ f f°`, simple `f° f ≤ 𝟙`) with `f ∋ = R`. -/
class PowerAllegory (C : Type u) [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] extends Allegory C where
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

/-- `dom (R S) ≤ dom R`: below `𝟙`, and by `modular'` below `R R°`. -/
theorem dom_comp_le (R : X ⟶ Y) (S : Y ⟶ Z) : dom (R ≫ S) ≤ dom R :=
  le_inf inf_le_left <|
    calc dom (R ≫ S) = (R ≫ (S ≫ (R ≫ S)°)) ⊓ 𝟙 X := by rw [dom, inf_comm, Category.assoc]
      _ ≤ R ≫ ((S ≫ (R ≫ S)°) ⊓ (R° ≫ 𝟙 X)) := modular' _ _ _
      _ ≤ R ≫ (R° ≫ 𝟙 X) := comp_mono le_rfl inf_le_right
      _ = R ≫ R° := by rw [Category.comp_id]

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

/-- A coreflexive is idempotent: `C ≤ 𝟙 ⟹ C C = C`; `≥` reads `C = dom C C` with `dom C ≤ C C° ≤ C`. -/
theorem corefl_comp_self {C : X ⟶ X} (h : C ≤ 𝟙 X) : C ≫ C = C :=
  le_antisymm
    (calc C ≫ C ≤ C ≫ 𝟙 X := comp_mono le_rfl h
      _ = C := Category.comp_id _)
    (calc C = dom C ≫ C := (dom_comp_self C).symm
      _ ≤ (C ≫ C°) ≫ C := comp_mono inf_le_right le_rfl
      _ ≤ (C ≫ 𝟙 X) ≫ C := comp_mono (comp_mono le_rfl ((recip_mono h).trans recip_id.le)) le_rfl
      _ = C ≫ C := by rw [Category.comp_id])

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

end Allegory

namespace DivisionAllegory
variable {C : Type u} [Category.{v} C] [∀ X Y : C, SemilatticeInf (X ⟶ Y)] [DivisionAllegory C] {V X Y Z : C}

/-- Right adjoints compose: `R / (S₁ S₂) = (R / S₂) / S₁`. -/
theorem rdiv_comp (R : V ⟶ Z) (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) : rdiv R (S₁ ≫ S₂) = rdiv (rdiv R S₂) S₁ :=
  eq_of_forall_le_iff fun T => calc
    T ≤ rdiv R (S₁ ≫ S₂) ↔ T ≫ S₁ ≫ S₂ ≤ R := (galois_rdiv _ _ _).symm
    _ ↔ (T ≫ S₁) ≫ S₂ ≤ R := by rw [Category.assoc]
    _ ↔ T ≫ S₁ ≤ rdiv R S₂ := galois_rdiv _ _ _
    _ ↔ T ≤ rdiv (rdiv R S₂) S₁ := galois_rdiv _ _ _

/-- `(S₁ S₂) \ R = S₂ \ (S₁ \ R)`. -/
theorem ldiv_comp (S₁ : V ⟶ X) (S₂ : X ⟶ Y) (R : V ⟶ Z) : ldiv (S₁ ≫ S₂) R = ldiv S₂ (ldiv S₁ R) :=
  eq_of_forall_le_iff fun T => calc
    T ≤ ldiv (S₁ ≫ S₂) R ↔ (S₁ ≫ S₂) ≫ T ≤ R := (galois_ldiv _ _ _).symm
    _ ↔ S₁ ≫ S₂ ≫ T ≤ R := by rw [Category.assoc]
    _ ↔ S₂ ≫ T ≤ ldiv S₁ R := galois_ldiv _ _ _
    _ ↔ T ≤ ldiv S₂ (ldiv S₁ R) := galois_ldiv _ _ _

end DivisionAllegory

/-! ### `Core.Rel` is a division and power allegory: the fields, proved pointwise -/

instance : Allegory RelObj.{u} where
  recip R := flip R
  recip_recip _ := rfl
  recip_comp _ _ := Relation.flip_comp
  recip_mono := Rel.recip_mono
  comp_mono := Rel.comp_mono
  modular := Rel.modular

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

/-- Locality: `𝓓 (R 𝓓 S) = 𝓓 (R S)` -/
theorem dom_comp_dom (R : Rel α β) (S : Rel β γ) : 𝓓 (R ≫ 𝓓 S) = 𝓓 (R ≫ S) :=
  Allegory.dom_comp_dom (C := RelObj) (X := .of α) (Y := .of β) (Z := .of γ) R S

/-- An `R` above `𝟙` is entire: `𝟙 ⊑ R ⟹ 𝓓 R = 𝟙` -/
theorem dom_eq_id_of_id_le {R : Rel α α} (h : 𝟙 α ≤ R) : 𝓓 R = 𝟙 α :=
  Allegory.dom_eq_id_of_id_le (C := RelObj) (X := .of α) h

/-- Right adjoints compose: `X / (S₁ S₂) = (X / S₂) / S₁` -/
theorem rdiv_comp (X : Rel α δ) (S₁ : Rel β γ) (S₂ : Rel γ δ) : rdiv X (S₁ ≫ S₂) = rdiv (rdiv X S₂) S₁ :=
  DivisionAllegory.rdiv_comp (C := RelObj) (V := .of α) (X := .of β) (Y := .of γ) (Z := .of δ) X S₁ S₂

/-- `(S₁ S₂) \ X = S₂ \ (S₁ \ X)` -/
theorem ldiv_comp (S₁ : Rel α β) (S₂ : Rel β γ) (X : Rel α δ) : ldiv (S₁ ≫ S₂) X = ldiv S₂ (ldiv S₁ X) :=
  DivisionAllegory.ldiv_comp (C := RelObj) (V := .of α) (X := .of β) (Y := .of γ) (Z := .of δ) S₁ S₂ X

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
