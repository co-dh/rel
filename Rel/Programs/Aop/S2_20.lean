module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Distributive-allegory laws of freyd §2.2 (`Freyd/S2_20.lean`) as Lean declarations

Not restated: `recipZero` (`𝟘° = 𝟘`) holds by definition (`rel_step [] rfl` at a use); the four equations of the
freyd `Coproduct` (§2.214, 05-datatypes.typ:180,187) are the laws `inlInlRecip`, `inrInrRecip`, `inlInrRecip`,
`inrInlRecip` of `Rel.Lang.Laws.Prog`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B : Obj}

/-- Freyd.Alg.recip_union (00-laws.typ:18): `(R ∪ S)° = S° ∪ R°`. -/
theorem recipUnion (R S : A ⟶ B) : (R ⊔ S)° = S° ⊔ R° :=
  calc (R ⊔ S)° = R° ⊔ S° := Core.Rel.recip_union R S
    _ = S° ⊔ R° := sup_comm (R°) (S°)

/-- Freyd.Alg.Coproduct.recip_union_eq_id (05-datatypes.typ:191): `inl° inl ∪ inr° inr = 𝟙`. -/
theorem recipUnionEqId : (inl° ≫ (inl : A ⟶ A + B)) ⊔ (inr° ≫ inr) = 𝟙 :=
  calc (inl° ≫ (inl : A ⟶ A + B)) ⊔ (inr° ≫ inr) = 𝟙 := by rel_step [inl, inr] Core.Rel.inl_inr_union

end Rel.Programs.Aop
