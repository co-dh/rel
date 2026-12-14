import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of AOP §10.4 TeX (`AOP/A10_4_Tex.lean`) as Lean declarations

`texFusion` (`⦇e, S⦈ʳ ⊑ ⦇e', S'⦈ʳ R`) is the law `foldRFusion` (Prog.lean, folds). `texGreedy` keeps its proof in
`Rel.Lang.Laws.AopA10_4_Tex` (`Tm.texGreedy_den`, a case split on the sum). Not ported: `round_recip`, `digit_unique`, `f_agree`,
`tex_extern`, `run_*`, `f_nil`, `f_cons`, `f_eq`, `tex_f`, `tex_laws` (host `Real`/`Int`/`Fin` arithmetic and
`#eval` runs, no relation statement). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {B C D : Obj}

/-- Freyd.Alg.RelSet.Tex.tex_fusion_condition (10-greedy.typ:44): `[e, ⟨π₁,π₂R⟩ S] ⊑ [e', S'] R`. -/
theorem texFusionCondition (e : Obj.one ⟶ B) (S : D × B ⟶ B) (e' : Obj.one ⟶ C) (S' : D × C ⟶ C) (R : C ⟶ B)
    (h1 : e ≤ e' ≫ R) (h2 : ⟨π₁, π₂ ≫ R⟩ ≫ S ≤ S' ≫ R) : junc e (⟨π₁, π₂ ≫ R⟩ ≫ S) ≤ junc e' S' ≫ R :=
  calc junc e (⟨π₁, π₂ ≫ R⟩ ≫ S) ≤ junc (e' ≫ R) (S' ≫ R) := Core.Rel.junc_mono h1 h2
    _ = junc e' S' ≫ R := by rel_step [junc] (Core.Rel.junc_comp e' S' R)

end Rel.Programs.Aop
