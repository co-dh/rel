import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §8.1 (`AOP/A8_1.lean`, thinning), as Lean declarations

Not ported: `singletonMap_comp_eps` (00-laws.typ:442, `τ ≫ ∋ = 𝟙`) is the old prelude's `lamEps` at `R = 𝟙`, and
one citation, which a calc row may not be; `recip_comp_Λ_le_recip_eps` (00-laws.typ:428) needs a Λ-cancellation law
Laws/Prog lacks. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- freyd `thinRel Q`: `thin(Q) = (∋/∋) ∩ (∋° \ (Q° ∋°))`, the sublists each of whose dropped members is `Q`-below a
kept one. -/
def thin (Q : A ⟶ A) : A.L ⟶ A.L := ∋ / ∋ ⊓ ∋° \ (Q° ≫ ∋°)

/-- Companion (8.1a) row 2 (p.80), Freyd.Alg.thinRel_comp_eps_le (08-thinning.typ:35): thinning only shrinks, by the counit of `(· ≫ ∋) ⊣ (· / ∋)`. -/
theorem thinRelCompEpsLe (Q : A ⟶ A) : thin Q ≫ ∋ ≤ ∋ :=
  calc thin Q ≫ ∋ = (∋ / ∋ ⊓ ∋° \ (Q° ≫ ∋°)) ≫ ∋ := by rel_step [thin] rfl
    _ ≤ (∋ / ∋) ≫ ∋ := Core.Rel.comp_mono inf_le_left le_rfl
    _ ≤ ∋ := GaloisConnection.l_u_le (Core.Rel.galois_rdiv ∋) ∋

/-- Companion (8.1a) row 4 (p.80), Freyd.Alg.thinRel_mono (08-thinning.typ:41): `∋° \ ·` is monotone, being the right adjoint of `∋° ≫ ·`. -/
theorem thinRelMono {Q R : A ⟶ A} (h : Q ≤ R) : thin Q ≤ thin R :=
  calc thin Q = ∋ / ∋ ⊓ ∋° \ (Q° ≫ ∋°) := by rel_step [thin] rfl
    _ ≤ ∋ / ∋ ⊓ ∋° \ (R° ≫ ∋°) := inf_le_inf_left (∋ / ∋)
        (GaloisConnection.monotone_u (Core.Rel.galois_ldiv ∋°) (Core.Rel.comp_mono (Core.Rel.recip_mono h) le_rfl))
    _ = thin R := by rel_step [thin] rfl

/-- Companion (8.1a) row 5 (p.80), Freyd.Alg.id_le_thinRel (08-thinning.typ:43): a reflexive `Q` keeps the whole list, by the units of
`(· ≫ ∋) ⊣ (· / ∋)` and `(∋° ≫ ·) ⊣ (∋° \ ·)`. -/
theorem idLeThinRel {Q : A ⟶ A} (h : 𝟙 ≤ Q) : 𝟙 ≤ thin Q :=
  calc 𝟙 ≤ (𝟙 ≫ ∋) / ∋ ⊓ ∋° \ (∋° ≫ 𝟙) :=
        le_inf (GaloisConnection.le_u_l (Core.Rel.galois_rdiv ∋) 𝟙) (GaloisConnection.le_u_l (Core.Rel.galois_ldiv ∋°) 𝟙)
    _ = ∋ / ∋ ⊓ ∋° \ (𝟙° ≫ ∋°) := by rel_step [] rfl
    _ ≤ ∋ / ∋ ⊓ ∋° \ (Q° ≫ ∋°) := inf_le_inf_left (∋ / ∋)
        (GaloisConnection.monotone_u (Core.Rel.galois_ldiv ∋°) (Core.Rel.comp_mono (Core.Rel.recip_mono h) le_rfl))
    _ = thin Q := by rel_step [thin] rfl

end Rel.Programs.Aop