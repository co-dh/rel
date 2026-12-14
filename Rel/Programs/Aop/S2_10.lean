import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Allegory laws of freyd §2.10 (`Freyd/S2_10.lean`), as Lean declarations

Ported from the `rel_program aopS2_10` rows. `recip_inter` and `dom_inter` are laws in `Rel/Lang/Laws/Prog.lean`; `recip_mono`, `dom_comp_le` are Core's and
`map_entire_le` is `idLeOfEntire` there, so none is restated. `recip_id` is `𝟙° = 𝟙` by definition; `map_comp` is
`entireComp` with `simpleComp`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C : Obj}

/-- Freyd.Alg.entire_comp (00-laws.typ:275): entire relations compose. -/
theorem entireComp {R : A ⟶ B} {S : B ⟶ C} (hR : dom R = 𝟙) (hS : dom S = 𝟙) : dom (R ≫ S) = 𝟙 :=
  calc dom (R ≫ S) = dom (R ≫ dom S) := by rel_step [dom] (Core.Rel.dom_comp_dom R S)
    _ = dom (R ≫ 𝟙) := by rel_step [] hS
    _ = dom R := by rel_step [] rfl
    _ = 𝟙 := hR

/-- Freyd.Alg.entire_of_comp_entire (00-laws.typ:280): `R` is entire when `R S` is. -/
theorem entireOfCompEntire {R : A ⟶ B} {S : B ⟶ C} (h : dom (R ≫ S) = 𝟙) : dom R = 𝟙 :=
  calc dom R = dom R ⊓ 𝟙 := by rel_step [dom] (inf_of_le_left (inf_le_left (a := 𝟙) (b := R ≫ R°)))
    _ = dom R ⊓ dom (R ≫ S) := by rel_step [] h
    _ = dom (R ≫ S) ⊓ dom R := inf_comm _ _
    _ = dom (R ≫ S) := by rel_step [dom] (inf_of_le_left (Core.Rel.dom_comp_le R S))
    _ = 𝟙 := h

/-- Freyd.Alg.simple_comp (00-laws.typ:276): simple relations compose. -/
theorem simpleComp {f : A ⟶ B} {g : B ⟶ C} (hf : f° ≫ f ≤ 𝟙) (hg : g° ≫ g ≤ 𝟙) : (f ≫ g)° ≫ (f ≫ g) ≤ 𝟙 :=
  calc (f ≫ g)° ≫ (f ≫ g) = g° ≫ ((f° ≫ f) ≫ g) := by rel_step [] rfl
    _ ≤ g° ≫ (𝟙 ≫ g) := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono hf le_rfl)
    _ = g° ≫ g := by rel_step [] rfl
    _ ≤ 𝟙 := hg

/-- The `⊒` of Freyd.Alg.eq_of_le_entire_simple: `Y = 𝟙 Y ⊑ X X° Y ⊑ X Y° Y ⊑ X`. -/
theorem eqOfLeEntireSimpleGe {X Y : A ⟶ B} (hX : dom X = 𝟙) (hY : Y° ≫ Y ≤ 𝟙) (h : X ≤ Y) : Y ≤ X :=
  calc Y = 𝟙 ≫ Y := by rel_step [] rfl
    _ ≤ (X ≫ X°) ≫ Y := Core.Rel.comp_mono (idLeOfEntire hX) le_rfl
    _ ≤ (X ≫ Y°) ≫ Y := Core.Rel.comp_mono (Core.Rel.comp_mono le_rfl (Core.Rel.recip_mono h)) le_rfl
    _ = X ≫ (Y° ≫ Y) := by rel_step [] rfl
    _ ≤ X ≫ 𝟙 := Core.Rel.comp_mono le_rfl hY
    _ = X := by rel_step [] rfl

/-- Freyd.Alg.eq_of_le_entire_simple (07-optimisation.typ:679): an entire `X` below a simple `Y` is `Y`. -/
theorem eqOfLeEntireSimple {X Y : A ⟶ B} (hX : dom X = 𝟙) (hY : Y° ≫ Y ≤ 𝟙) (h : X ≤ Y) : X = Y :=
  calc X = X ⊓ Y := by rel_step [] (inf_of_le_left h)
    _ = Y := inf_of_le_right (eqOfLeEntireSimpleGe hX hY h)

end Rel.Programs.Aop
