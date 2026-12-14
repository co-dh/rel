import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §7.5 (`AOP/A7_5_Van.lean`, the van-loading greedy algorithm), as Lean declarations

A segment is a list `[α]` and a schedule a list of segments `[[α]]`; `new` is B&dM p.185's `(wrap × 𝟙) cons`.

Not ported:
- RH_le_R (07-optimisation.typ:1942) and inter_le_RH (1952): with `R;H ≜ R ⊓ (R° ⇨ H)` (Mathlib's `himp`) each is one
  citation, `inf_le_left` and `inf_le_inf_left R le_himp`.
- van_7_18 (1920): its `H = at(0) prefix° at(0)° ∪ nil° nil` reads a literal index table, which a law cannot name.
- RH_eq (1745), new_eq (1806), glue_eq (1811): syntactic identities of the definitions.
- RH_eq_strict (1749), R_eq (1687): need `length°` at `[[α]]`, which has no universe.
- partition_cata (1721): `partition` is a host function on `ConsList`.
- old_eq (1816), prog_le_greedy (2043), secure_bmax (1767), secure_prefix (1761), van_7_14 (1876), van_7_19..21
  (1961-1963), van_mono (1956), van_mono_new (1915), van_strict_old (2015), van_fusion_cond (1826), van_laws (2034),
  van_spec (1732): need a signed amount and capacity, which the prelude cannot define.
- run_glue (2057), run_new (2061), run_offers (2053), run_van (2050): `#eval` checks, no relation statement. -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A : Obj}

/-- B&dM p.185 `new = (wrap × 𝟙) cons`: open the segment `[a]` in front of the schedule. -/
def new : A × A.L.L ⟶ A.L.L := (Λ 𝟙 ≫ elems × 𝟙) ≫ cons

/-- Freyd.Alg.RelSet.Van.new_eq_cons (07-optimisation.typ:1889): the two products act on disjoint halves. -/
theorem newEqCons (R : A.L.L ⟶ A.L.L) : (𝟙 × R) ≫ new = (Λ 𝟙 ≫ elems × R) ≫ cons :=
  calc (𝟙 × R) ≫ new = ((𝟙 × R) ≫ (Λ 𝟙 ≫ elems × 𝟙)) ≫ cons := by rel_step [new] rfl
    _ = (𝟙 ≫ Λ 𝟙 ≫ elems × R ≫ 𝟙) ≫ cons := by rel_step [prod] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 (Λ 𝟙 ≫ elems) R 𝟙)
    _ = (Λ 𝟙 ≫ elems × R) ≫ cons := by rel_step [] rfl

/-- Freyd.Alg.RelSet.Van.cons_mono_R (07-optimisation.typ:1896), stronger form: `R = ℓ O ℓ°` for a map `ℓ` and an
entire `O`-monotone `u` with `cons ℓ = π₂ ℓ u`; the book's case is `ℓ = length`, `u = succ`, `O = ≤`. -/
theorem consMonoR {C : Obj} (ℓ : A.L.L ⟶ C) (O u : C ⟶ C) (h1 : π₂ ≫ ℓ ≫ u ≤ cons ≫ ℓ)
    (h2 : cons ≫ ℓ ≤ π₂ ≫ ℓ ≫ u) (h3 : u° ≫ O ≫ u ≤ O) (h4 : dom u = 𝟙) (h5 : dom ℓ = 𝟙) (h6 : ℓ° ≫ ℓ ≤ 𝟙) :
    (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons ≤ cons ≫ ℓ ≫ O ≫ ℓ° :=
  calc (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons = (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons ≫ 𝟙 := by rel_step [] rfl
    _ ≤ (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ cons ≫ ℓ ≫ ℓ° := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono le_rfl (idLeOfEntire h5))
    _ = (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ (cons ≫ ℓ) ≫ ℓ° := by rel_step [] rfl
    _ ≤ (𝟙 × ℓ ≫ O ≫ ℓ°) ≫ (π₂ ≫ ℓ ≫ u) ≫ ℓ° := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono h2 le_rfl)
    _ = ((𝟙 × ℓ ≫ O ≫ ℓ°) ≫ π₂) ≫ ℓ ≫ u ≫ ℓ° := by rel_step [] rfl
    _ ≤ (π₂ ≫ ℓ ≫ O ≫ ℓ°) ≫ ℓ ≫ u ≫ ℓ° := Core.Rel.comp_mono (prodCompSnd 𝟙 (ℓ ≫ O ≫ ℓ°)) le_rfl
    _ = (π₂ ≫ ℓ ≫ O) ≫ (ℓ° ≫ ℓ) ≫ u ≫ ℓ° := by rel_step [] rfl
    _ ≤ (π₂ ≫ ℓ ≫ O) ≫ 𝟙 ≫ u ≫ ℓ° := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono h6 le_rfl)
    _ = (π₂ ≫ ℓ) ≫ 𝟙 ≫ O ≫ u ≫ ℓ° := by rel_step [] rfl
    _ ≤ (π₂ ≫ ℓ) ≫ (u ≫ u°) ≫ O ≫ u ≫ ℓ° := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono (idLeOfEntire h4) le_rfl)
    _ = (π₂ ≫ ℓ ≫ u) ≫ (u° ≫ O ≫ u) ≫ ℓ° := by rel_step [] rfl
    _ ≤ (π₂ ≫ ℓ ≫ u) ≫ O ≫ ℓ° := Core.Rel.comp_mono le_rfl (Core.Rel.comp_mono h3 le_rfl)
    _ ≤ (cons ≫ ℓ) ≫ O ≫ ℓ° := Core.Rel.comp_mono h1 le_rfl
    _ = cons ≫ ℓ ≫ O ≫ ℓ° := by rel_step [] rfl

end Rel.Programs.Aop