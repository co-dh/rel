import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA4_2

/-! # Laws of freyd §4.2 (`AOP/A4_2.lean`), in Rel (laws: `Rel/Lang/Laws/AopA4_2.lean`) -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA4_2 where
    -- `S = R° ∧ Map R` is three theorems: `S = R°`, `dom(R) = 𝟙`, `R°R ⊑ 𝟙`
    theorem recipOfCompId(R : A ⟶ B, S : B ⟶ A) if 𝟙 ⊑ R S, S R ⊑ 𝟙 then S = R° by Rel.Lang.Tm.recip_of_comp_id_den  -- Freyd.Alg.recip_of_comp_id, 04-relations.typ:16
    lean theorem recipOfCompId' {α β : Type} (R : _root_.Rel α β) (S : _root_.Rel β α) (h1 : 𝟙 α ≤ R ≫ S)
        (h2 : S ≫ R ≤ 𝟙 β) : S = R° :=
      Core.Rel.ext fun b a => ⟨fun hs => let ⟨_, hr, _⟩ := h1 a a rfl; h2 b _ ⟨a, hs, hr⟩ ▸ hr,
        fun hr => let ⟨_, _, hs'⟩ := h1 a a rfl; (h2 _ b ⟨a, hs', hr⟩) ▸ hs'⟩
    -- Freyd.Alg.recip_of_comp_id (Map R, entire), 04-relations.typ:16
    lean theorem entireOfCompId' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El A.El) (h1 : Eq ≤ R0 ≫ R1) : Eq ⊓ R0 ≫ R0° = Eq := calc
        (Eq ⊓ R0 ≫ R0° : _root_.Rel A.El A.El)
        _ = (Eq ⊓ R0 ≫ R0° ⊓ Eq : _root_.Rel A.El A.El) := by rel_step [] (meetOfLe.rel (A := A) (B := A) (Eq ⊓ R0 ≫ R0°) (Eq) (by rel_step [] (domLeId.rel (A := A) (B := B) R0)))
        _ = (Eq ⊓ R0 ≫ R0° ⊓ (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0°) : _root_.Rel A.El A.El) := by rel_step [] (entireOfIdLe.rel (A := A) (R0 ≫ R1) (by rel_step [] h1))
        _ = (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° ⊓ (Eq ⊓ R0 ≫ R0°) : _root_.Rel A.El A.El) := by rel_step [] (meetComm.rel (A := A) (B := A) (Eq ⊓ R0 ≫ R0°) (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0°))
        _ = (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0° : _root_.Rel A.El A.El) := by rel_step [] (meetOfLe.rel (A := A) (B := A) (Eq ⊓ R0 ≫ R1 ≫ R1° ≫ R0°) (Eq ⊓ R0 ≫ R0°) (by rel_step [] (domComp.rel (A := A) (B := B) (C := A) R0 R1)))
        _ = (Eq : _root_.Rel A.El A.El) := by rel_step [] (entireOfIdLe.rel (A := A) (R0 ≫ R1) (by rel_step [] h1))
    -- Freyd.Alg.recip_of_comp_id (Map R, simple), 04-relations.typ:16: `recipOfCompId`, then the second premise
    lean theorem simpleOfCompId' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El A.El) (h1 : Eq ≤ R0 ≫ R1) (h2 : R1 ≫ R0 ≤ Eq) : R0° ≫ R0 ≤ Eq := calc
        (R0° ≫ R0 : _root_.Rel B.El B.El)
        _ = (R1 ≫ R0 : _root_.Rel B.El B.El) := by rel_step [] (recipOfCompId.rel (A := A) (B := B) R0 R1 (by rel_step [] h1) (by rel_step [] h2))
        _ ≤ (Eq : _root_.Rel B.El B.El) := by rel_step [] h2
    theorem simpleDistInterRecip(g : C ⟶ B, X : A ⟶ B, Y : A ⟶ B) if g°g ⊑ 𝟙 then (X ∩ Y) g° = (X g°) ∩ (Y g°) by Rel.Lang.Tm.simple_dist_inter_recip_den  -- Freyd.Alg.simple_dist_inter_recip, 00-laws.typ:79
    lean theorem simpleDistInterRecip' {α β γ : Type} (g : _root_.Rel γ β) (X Y : _root_.Rel α β)
        (hg : g° ≫ g ≤ 𝟙 β) : (X ⊓ Y) ≫ g° = (X ≫ g°) ⊓ (Y ≫ g°) :=
      Core.Rel.ext fun _ _ => ⟨fun ⟨b, ⟨hx, hy⟩, hc⟩ => ⟨⟨b, hx, hc⟩, ⟨b, hy, hc⟩⟩,
        fun ⟨⟨b, hx, hc⟩, ⟨_, hy, hc'⟩⟩ => ⟨b, ⟨hx, Rel.Lang.fun_of_simple hg hc' hc ▸ hy⟩, hc⟩⟩

end Rel.Programs
