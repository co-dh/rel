import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §4.4 (`AOP/A4_4.lean`) on maps and division, as Lean declarations

`impl_inter` and `impl_curry` are Mathlib's `himp_inf_distrib` and `himp_himp` (`⇨` is the Heyting implication of
the Boolean algebra of relations), so they are not restated. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D : Obj}

/-- Freyd.Alg.map_comp_div (00-laws.typ:109): `f (R / S) = (f R) / S` for a map `f`. Both sides are right adjoints:
`≤` by `/ S`'s unit, `≥` through `(f° ≫ ·) ⊣ (f ≫ ·)`. -/
theorem mapCompDiv {f : D ⟶ A} {R : A ⟶ C} {S : B ⟶ C} (hf : dom f = 𝟙) (hs : simple f) :
    f ≫ (R / S) = (f ≫ R) / S :=
  calc f ≫ (R / S) = (f ≫ R) / S := by
        rel_step [] (le_antisymm
          (GaloisConnection.le_u (Core.Rel.galois_rdiv S)
            (calc (f ≫ (R / S)) ≫ S = f ≫ ((R / S) ≫ S) := Relation.comp_assoc
              _ ≤ f ≫ R := Core.Rel.comp_mono le_rfl (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) R)))
          (GaloisConnection.le_u (Core.Rel.galois_map_comp
              (calc 𝟙 = dom f := hf.symm
                _ ≤ f ≫ f° := inf_le_right) hs)
            (GaloisConnection.le_u (Core.Rel.galois_rdiv S)
              (calc (f° ≫ ((f ≫ R) / S)) ≫ S = f° ≫ (((f ≫ R) / S) ≫ S) := Relation.comp_assoc
                _ ≤ f° ≫ (f ≫ R) := Core.Rel.comp_mono le_rfl (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) (f ≫ R))
                _ ≤ R := GaloisConnection.l_u_le (Core.Rel.galois_map_comp
                    (calc 𝟙 = dom f := hf.symm
                      _ ≤ f ≫ f° := inf_le_right) hs) R))))

/-- Freyd.Alg.div_comp_recip_map (00-laws.typ:124): `R / (f S) = (R / S) f°` for a map `f`: `/ f` and `· ≫ f°` are
both right adjoint to `· ≫ f`. -/
theorem divCompRecipMap {f : D ⟶ B} {R : A ⟶ C} {S : B ⟶ C} (hf : dom f = 𝟙) (hs : simple f) :
    R / (f ≫ S) = (R / S) ≫ f° :=
  calc R / (f ≫ S) = (R / S) / f := Core.Rel.rdiv_comp R f S
    _ = (R / S) ≫ f° := GaloisConnection.u_unique (Core.Rel.galois_rdiv f) (Core.Rel.galois_comp_map
        (calc 𝟙 = dom f := hf.symm
          _ ≤ f ≫ f° := inf_le_right) hs) (fun _ => rfl)

end Rel.Programs.Aop
