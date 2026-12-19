module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §4.4 (`AOP/A4_4.lean`) on maps and division, as Lean declarations

`impl_inter` and `impl_curry` are Mathlib's `himp_inf_distrib` and `himp_himp` (`⇨` is the Heyting implication of
the Boolean algebra of relations), so they are not restated. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D : Obj}

/-- `⊑` of Freyd.Alg.map_comp_div: through the unit and counit of `(· ≫ S) ⊣ (· / S)`. -/
theorem mapCompDivLe {f : D ⟶ A} {R : A ⟶ C} {S : B ⟶ C} : f ≫ (R / S) ≤ (f ≫ R) / S :=
  calc f ≫ (R / S) ≤ (f ≫ ((R / S) ≫ S)) / S := by
        rel_step [] (GaloisConnection.le_u_l (Core.Rel.galois_rdiv S) (f ≫ (R / S)))
    _ ≤ (f ≫ R) / S := GaloisConnection.monotone_u (Core.Rel.galois_rdiv S)
        (Core.Rel.comp_mono le_rfl (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) R))

/-- `⊒` of Freyd.Alg.map_comp_div: the units of `(f° ≫ ·) ⊣ (f ≫ ·)` and `(· ≫ S) ⊣ (· / S)`, then their counits. -/
theorem mapCompDivGe {f : D ⟶ A} {R : A ⟶ C} {S : B ⟶ C} (hf : dom f = 𝟙) (hs : simple f) :
    (f ≫ R) / S ≤ f ≫ (R / S) :=
  calc (f ≫ R) / S ≤ f ≫ (f° ≫ ((f ≫ R) / S)) :=
        GaloisConnection.le_u_l (Core.Allegory.galois_map_comp (C := Core.RelObj) (idLeOfEntire hf) hs) _
    _ ≤ f ≫ ((f° ≫ (((f ≫ R) / S) ≫ S)) / S) := by
        rel_step [] (Core.Rel.comp_mono (le_refl f) (GaloisConnection.le_u_l (Core.Rel.galois_rdiv S) (f° ≫ ((f ≫ R) / S))))
    _ ≤ f ≫ ((f° ≫ (f ≫ R)) / S) := Core.Rel.comp_mono le_rfl (GaloisConnection.monotone_u (Core.Rel.galois_rdiv S)
        (Core.Rel.comp_mono le_rfl (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) (f ≫ R))))
    _ ≤ f ≫ (R / S) := Core.Rel.comp_mono le_rfl (GaloisConnection.monotone_u (Core.Rel.galois_rdiv S)
        (GaloisConnection.l_u_le (Core.Allegory.galois_map_comp (C := Core.RelObj) (idLeOfEntire hf) hs) R))

/-- Companion (0.9a) row 7, p.5 (Freyd.Alg.map_comp_div): `f (R / S) = (f R) / S` for a map `f`, the meet of `mapCompDivLe` and
`mapCompDivGe`. -/
theorem mapCompDiv {f : D ⟶ A} {R : A ⟶ C} {S : B ⟶ C} (hf : dom f = 𝟙) (hs : simple f) :
    f ≫ (R / S) = (f ≫ R) / S :=
  calc f ≫ (R / S) = f ≫ (R / S) ⊓ (f ≫ R) / S := by
        rel_step [] (inf_of_le_left (mapCompDivLe (f := f) (R := R) (S := S)))
    _ = (f ≫ R) / S := inf_of_le_right (mapCompDivGe hf hs)

/-- Companion (0.9a) row 8, p.5 (Freyd.Alg.div_comp_recip_map): `R / (f S) = (R / S) f°` for a map `f`: division by `f S` is
division by `S` then by `f`, and `/ f` is `· f°` (`divMap`). -/
theorem divCompRecipMap {f : D ⟶ B} {R : A ⟶ C} {S : B ⟶ C} (hf : dom f = 𝟙) (hs : simple f) :
    R / (f ≫ S) = (R / S) ≫ f° :=
  calc R / (f ≫ S) = (R / S) / f := by rel_step [] (Core.DivisionAllegory.rdiv_comp (C := Core.RelObj) R f S)
    _ = (R / S) ≫ f° := divMap hf hs

end Rel.Programs.Aop

