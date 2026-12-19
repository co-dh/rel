module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Product laws of freyd §5.2 (`AOP/A5_2.lean`), as Lean declarations

`pair_outl`, `pair_outr`, `pair_recip_pair`, `recip_pair_pair_le` and `comp_pair_le` are laws of the product in
`Rel/Lang/Laws/Prog.lean`, so they are not restated; `prodMap_outl_le` and `prodMap_outr_le` are `pairOutlLe` and
`pairOutrLe` at `⟨π₁ R, π₂ S⟩`; `unzip_lax` needs a relator variable, which Rel has not. The den-level proofs of
the former `rel_program aopA5_2` rows stay in `Rel/Lang/Laws/AopA5_2.lean`. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D E : Obj}

/-- Companion (5.2a), p.17 (Freyd.Alg.RelProd.pair_outl_le): `⟨R, S⟩ π₁ ⊑ R`: `⟨R, S⟩ π₁ = dom(S) R` (5.6), and a
domain is coreflexive. -/
theorem pairOutlLe (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₁ ≤ R :=
  calc ⟨R, S⟩ ≫ π₁ = dom S ≫ R := pairOutl R S
    _ ≤ R := by rel_step [] (Core.Rel.comp_mono (domLeId S) (le_refl R))

/-- Companion (5.2a), p.17 (Freyd.Alg.RelProd.pair_outr_le): `⟨R, S⟩ π₂ ⊑ S`: `⟨R, S⟩ π₂ = dom(R) S` (5.7), and a
domain is coreflexive. -/
theorem pairOutrLe (R : C ⟶ A) (S : C ⟶ B) : ⟨R, S⟩ ≫ π₂ ≤ S :=
  calc ⟨R, S⟩ ≫ π₂ = dom R ≫ S := pairOutr R S
    _ ≤ S := by rel_step [] (Core.Rel.comp_mono (domLeId R) (le_refl S))

/-- Companion (5.3), §5.2.2 Absorption, p.17 (Freyd.Alg.RelProd.pair_prodMap): `⟨X, Y⟩ (R × S) = ⟨X R, Y S⟩`, with
`R × S = ⟨π₁ R, π₂ S⟩` (5.2). -/
theorem pairProdMap (X : A ⟶ B) (Y : A ⟶ C) (R : B ⟶ D) (S : C ⟶ E) :
    ⟨X, Y⟩ ≫ ⟨π₁ ≫ R, π₂ ≫ S⟩ = ⟨X ≫ R, Y ≫ S⟩ :=
  calc ⟨X, Y⟩ ≫ ⟨π₁ ≫ R, π₂ ≫ S⟩ = ⟨X ≫ R, Y ≫ S⟩ := by
        rel_step [] (Core.Rel.rpair_rprodMap X Y R S)

/-- Companion (5.2.2a) row 3, p.18 (Freyd.Alg.RelProd.map_comp_pair): `f ⟨R, S⟩ = ⟨f R, f S⟩` for a simple `f`, the meet of
`compPairLe` and `mapCompPairGe`. -/
theorem mapCompPair {f : A ⟶ B} (R : B ⟶ C) (S : B ⟶ D) (hs : f° ≫ f ≤ 𝟙) : f ≫ ⟨R, S⟩ = ⟨f ≫ R, f ≫ S⟩ :=
  calc f ≫ ⟨R, S⟩ = f ≫ ⟨R, S⟩ ⊓ ⟨f ≫ R, f ≫ S⟩ := by rel_step [] (inf_of_le_left (compPairLe f R S))
    _ = ⟨f ≫ R, f ≫ S⟩ := inf_of_le_right (mapCompPairGe R S hs)

end Rel.Programs.Aop
