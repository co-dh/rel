import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA4_5

/-! # Laws of freyd §4.5 (`AOP/A4_5.lean`, subtraction), in Rel (laws: `Rel/Lang/Laws/AopA4_5.lean`) -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA4_5 where
    theorem subZero(R : A ⟶ B) : R − 𝟘 = R by Rel.Lang.Tm.sub_zero_den  -- Freyd.Alg.sub_zero, 06-recursive.typ:552
    lean theorem subZero' {α β : Type} (R : _root_.Rel α β) : R \ ⊥ = R := sdiff_bot
    theorem unionSubAbsorb(R : A ⟶ B, S : A ⟶ B) : R ∪ (S − R) = R ∪ S by Rel.Lang.Tm.union_sub_absorb_den  -- Freyd.Alg.union_sub_absorb, 06-recursive.typ:554
    lean theorem unionSubAbsorb' {α β : Type} (R S : _root_.Rel α β) : R ⊔ S \ R = R ⊔ S := sup_sdiff_self_right R S
    theorem subUnion(R : A ⟶ B, S : A ⟶ B, T : A ⟶ B) : R − (S ∪ T) = (R − S) − T by Rel.Lang.Tm.sub_union_den  -- Freyd.Alg.sub_union, 06-recursive.typ:557
    lean theorem subUnion' {α β : Type} (R S T : _root_.Rel α β) : R \ (S ⊔ T) = (R \ S) \ T := sdiff_sdiff_left.symm
    theorem unionSubDistrib(R : A ⟶ B, S : A ⟶ B, T : A ⟶ B) : (R ∪ S) − T = (R − T) ∪ (S − T) by Rel.Lang.Tm.union_sub_distrib_den  -- Freyd.Alg.union_sub_distrib, 06-recursive.typ:560
    lean theorem unionSubDistrib' {α β : Type} (R S T : _root_.Rel α β) : (R ⊔ S) \ T = R \ T ⊔ S \ T := sup_sdiff

end Rel.Programs
