module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Division laws of freyd §2.30 (`Freyd/S2_30.lean`) as Lean declarations

Not restated, cited instead:
`divCompLe` is `GaloisConnection.l_u_le (Core.Rel.galois_rdiv S)`, `leftDivCompLe` the same of
`Core.Rel.galois_ldiv S`; `divCompAssoc`, `divInterEq`, `divUnion`, `leftDivComp`, `leftDivInter` are
`Core.Rel.rdiv_comp`, `rdiv_inter`, `rdiv_union`, `ldiv_comp`, `ldiv_inter`; `leftDivDiv` is the law
`Rel.Prog.ldivRdiv`; `divSelfCompSelfLe` is `divComp X X X` and `divSelfCompSelfGe` a step of `divSelfCompSelf`.
Not ported: `divOne` (Freyd.Alg.div_one), `R / 𝟙 = R`, needs no universe here but restates `Relation.comp_eq` under
the adjunction; it is `GaloisConnection.u_unique` of `· 𝟙`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D : Obj}

/-- Companion (0.9a) row 10, p.5 (Freyd.Alg.one_le_div_self): `𝟙 ⊑ X / X`, the unit of `· X ⊣ · / X` at `𝟙`. -/
theorem oneLeDivSelf (X : A ⟶ B) : 𝟙 ≤ X / X :=
  calc 𝟙 ≤ (𝟙 ≫ X) / X := GaloisConnection.le_u_l (Core.Rel.galois_rdiv X) _
    _ = X / X := by rel_step [] rfl

/-- Companion (0.9a) row 9, p.5 (Freyd.Alg.div_comp): `(X / S) (S / W) ⊑ X / W`: the unit of `· W ⊣ · / W`, then
the counits `(S / W) W ⊑ S` and `(X / S) S ⊑ X`. -/
theorem divComp (X : A ⟶ D) (S : B ⟶ D) (W : C ⟶ D) : (X / S) ≫ (S / W) ≤ X / W :=
  calc (X / S) ≫ (S / W) ≤ ((X / S) ≫ ((S / W) ≫ W)) / W := by
        rel_step [] (GaloisConnection.le_u_l (Core.Rel.galois_rdiv W) ((X / S) ≫ (S / W)))
    _ ≤ ((X / S) ≫ S) / W := GaloisConnection.monotone_u (Core.Rel.galois_rdiv W)
        (Core.Rel.comp_mono le_rfl (GaloisConnection.l_u_le (Core.Rel.galois_rdiv W) S))
    _ ≤ X / W := GaloisConnection.monotone_u (Core.Rel.galois_rdiv W) (GaloisConnection.l_u_le (Core.Rel.galois_rdiv S) X)

/-- Companion (0.9a) row 12, p.5 (Freyd.Alg.div_self_comp): `(X / X) X = X`: the counit below, `oneLeDivSelf` above. -/
theorem divSelfComp (X : A ⟶ B) : (X / X) ≫ X = X :=
  calc (X / X) ≫ X = ((X / X) ≫ X) ⊓ X := by
        rel_step [] (inf_of_le_left (GaloisConnection.l_u_le (Core.Rel.galois_rdiv X) X))
    _ = X := by rel_step [] (inf_of_le_right (Core.Rel.comp_mono (oneLeDivSelf X) (le_refl X)))

/-- Companion (0.9a) row 11, p.5 (Freyd.Alg.div_self_comp_self): `(X / X) (X / X) = X / X`: `divComp` below, `oneLeDivSelf`
above. -/
theorem divSelfCompSelf (X : A ⟶ B) : (X / X) ≫ (X / X) = X / X :=
  calc (X / X) ≫ (X / X) = ((X / X) ≫ (X / X)) ⊓ (X / X) := by rel_step [] (inf_of_le_left (divComp X X X))
    _ = X / X := by rel_step [] (inf_of_le_right (Core.Rel.comp_mono (oneLeDivSelf X) (le_refl (X / X))))

end Rel.Programs.Aop
