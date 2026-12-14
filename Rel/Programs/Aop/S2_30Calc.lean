import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Division laws of freyd §2.30 (`Freyd/S2_30.lean`) as Lean declarations

Beside `S2_30.lean`, which `A6_3`, `A6_7` and `CylinderList` still import. Not restated, cited instead:
`divCompLe` is `GaloisConnection.l_u_le (Core.Rel.galois_rdiv S)`, `leftDivCompLe` the same of
`Core.Rel.galois_ldiv S`; `divCompAssoc`, `divInterEq`, `divUnion`, `leftDivComp`, `leftDivInter` are
`Core.Rel.rdiv_comp`, `rdiv_inter`, `rdiv_union`, `ldiv_comp`, `ldiv_inter`; `leftDivDiv` is the law
`Rel.Prog.ldivRdiv`; `divSelfCompSelfLe` is `divComp X X X` and `divSelfCompSelfGe` a step of `divSelfCompSelf`.
Not ported: `divOne` (Freyd.Alg.div_one), `R / 𝟙 = R`, needs no universe here but restates `Relation.comp_eq` under
the adjunction; it is `GaloisConnection.u_unique` of `· 𝟙`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D : Obj}

/-- Freyd.Alg.one_le_div_self (00-laws.typ:338): `𝟙 ⊑ X / X`, the unit of `· X ⊣ · / X` at `𝟙`. -/
theorem oneLeDivSelf (X : A ⟶ B) : 𝟙 ≤ X / X :=
  calc 𝟙 ≤ (𝟙 ≫ X) / X := GaloisConnection.le_u_l (Core.Rel.galois_rdiv X) _
    _ = X / X := by rel_step [] rfl

/-- Freyd.Alg.div_comp (00-laws.typ:334): `(X / S) (S / W) ⊑ X / W`, by the adjunction `· W ⊣ · / W`. -/
theorem divComp (X : A ⟶ D) (S : B ⟶ D) (W : C ⟶ D) : (X / S) ≫ (S / W) ≤ X / W :=
  calc (X / S) ≫ (S / W) ≤ (((X / S) ≫ (S / W)) ≫ W) / W := GaloisConnection.le_u_l (Core.Rel.galois_rdiv W) _
    _ = ((X / S) ≫ ((S / W) ≫ W)) / W := by rel_step [] rfl
    _ ≤ ((X / S) ≫ S) / W := GaloisConnection.monotone_u (Core.Rel.galois_rdiv W)
        (Core.Rel.comp_mono le_rfl (GaloisConnection.l_u_le (Core.Rel.galois_rdiv W) S))
    _ ≤ X / W := GaloisConnection.monotone_u (Core.Rel.galois_rdiv W) (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) X)

/-- Freyd.Alg.div_self_comp (00-laws.typ:346): `(X / X) X = X`: the counit below, `oneLeDivSelf` above. -/
theorem divSelfComp (X : A ⟶ B) : (X / X) ≫ X = X :=
  calc (X / X) ≫ X = ((X / X) ≫ X) ⊓ X := by
        rel_step [] (inf_of_le_left (GaloisConnection.l_u_le (Core.Rel.galois_rdiv X) X))
    _ = X := by rel_step [] (inf_of_le_right (Core.Rel.comp_mono (oneLeDivSelf X) (le_refl X)))

/-- Freyd.Alg.div_self_comp_self (00-laws.typ:342): `(X / X) (X / X) = X / X`: `divComp` below, `oneLeDivSelf`
above. -/
theorem divSelfCompSelf (X : A ⟶ B) : (X / X) ≫ (X / X) = X / X :=
  calc (X / X) ≫ (X / X) = ((X / X) ≫ (X / X)) ⊓ (X / X) := by rel_step [] (inf_of_le_left (divComp X X X))
    _ = X / X := by rel_step [] (inf_of_le_right (Core.Rel.comp_mono (oneLeDivSelf X) (le_refl (X / X))))

end Rel.Programs.Aop
