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

/-- companion §10.4 (10.4b) (p.150), the fusion condition of `⦇[arb,step]⦈ ⊑ val inrange°` at
    `F(X) = 𝟙 + D × X`, `R = inrange°`: `F(R) [e, S] ⊑ [e', S'] R`. -/
theorem texFusionCondition (e : Obj.one ⟶ B) (S : D × B ⟶ B) (e' : Obj.one ⟶ C) (S' : D × C ⟶ C) (R : C ⟶ B)
    (h1 : e' ≫ R = e) (h2 : (𝟙 × R) ≫ S ≤ S' ≫ R) : [inl, (𝟙 × R) ≫ inr] ≫ [e, S] ≤ [e', S'] ≫ R :=
  calc [inl, (𝟙 × R) ≫ inr] ≫ [e, S] = [e, (𝟙 × R) ≫ S] := by rel_step [] (Core.Rel.sumMap_junc 𝟙 (𝟙 × R) e S)
    _ ≤ [e, S' ≫ R] := by rel_step [] (Core.Rel.junc_mono (le_refl e) h2)
    _ = [e' ≫ R, S' ≫ R] := by rel_step [] h1.symm
    _ = [e', S'] ≫ R := by rel_step [] (Core.Rel.junc_comp e' S' R)

end Rel.Programs.Aop
