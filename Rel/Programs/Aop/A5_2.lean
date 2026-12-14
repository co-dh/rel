import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Product laws of freyd §5.2 (`AOP/A5_2.lean`), as Lean declarations

`pair_outl`, `pair_outr`, `pair_recip_pair`, `recip_pair_pair_le` and `comp_pair_le` are laws of the product in
`Rel/Lang/Laws/Prog.lean`, so they are not restated; `prodMap_outl_le` and `prodMap_outr_le` are `pairOutlLe` and
`pairOutrLe` at `⟨π₁ R, π₂ S⟩`; `unzip_lax` needs a relator variable, which Rel has not. The den-level proofs of
the former `rel_program aopA5_2` rows stay in `Rel/Lang/Laws/AopA5_2.lean`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D E : Obj}

/-- Freyd.Alg.RelProd.pair_outl_le (05-datatypes.typ:63): `⟨R, S⟩ π₁ ⊑ R`. -/
theorem pairOutlLe (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₁ ≤ R :=
  calc ⟨R, S⟩ ≫ π₁ = dom S ≫ R := pairOutl R S
    _ ≤ 𝟙 ≫ R := Core.Rel.comp_mono inf_le_left le_rfl
    _ = R := by rel_step [] rfl

/-- Freyd.Alg.RelProd.pair_outr_le (05-datatypes.typ:63): `⟨R, S⟩ π₂ ⊑ S`. -/
theorem pairOutrLe (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₂ ≤ S :=
  calc ⟨R, S⟩ ≫ π₂ = dom R ≫ S := pairOutr R S
    _ ≤ 𝟙 ≫ S := Core.Rel.comp_mono inf_le_left le_rfl
    _ = S := by rel_step [] rfl

/-- Freyd.Alg.RelProd.pair_prodMap (05-datatypes.typ:100): `⟨X, Y⟩ ⟨π₁ R, π₂ S⟩ = ⟨X R, Y S⟩`. -/
theorem pairProdMap (X : A ⟶ B) (Y : A ⟶ C) (R : B ⟶ D) (S : C ⟶ E) :
    ⟨X, Y⟩ ≫ ⟨π₁ ≫ R, π₂ ≫ S⟩ = ⟨X ≫ R, Y ≫ S⟩ :=
  calc ⟨X, Y⟩ ≫ ⟨π₁ ≫ R, π₂ ≫ S⟩ = ⟨X, Y⟩ ≫ prod R S := by rel_step [pair, π₁, π₂, prod] rfl
    _ = ⟨X ≫ R, Y ≫ S⟩ := Core.Rel.rpair_rprodMap X Y R S

/-- Freyd.Alg.RelProd.map_comp_pair (05-datatypes.typ:124): `f ⟨R, S⟩ = ⟨f R, f S⟩` for a simple `f`, the meet of
`compPairLe` and `mapCompPairGe`. -/
theorem mapCompPair {f : A ⟶ B} (R : B ⟶ C) (S : B ⟶ D) (hs : f° ≫ f ≤ 𝟙) : f ≫ ⟨R, S⟩ = ⟨f ≫ R, f ≫ S⟩ :=
  calc f ≫ ⟨R, S⟩ = f ≫ ⟨R, S⟩ ⊓ ⟨f ≫ R, f ≫ S⟩ := by rel_step [] (inf_of_le_left (compPairLe f R S))
    _ = ⟨f ≫ R, f ≫ S⟩ := inf_of_le_right (mapCompPairGe R S hs)

end Rel.Programs.Aop
