module

public import Rel.Lang.RelAttr
public import Rel.Lang.Hom
public import Rel.Lang.Laws.Prog
public import Rel.Programs.Prelude.Lean

@[expose] public section

rel_module

/-! # Laws of freyd §9.4 (`AOP/A9_4_Code.lean`) as Lean declarations

`F(U,V) = 𝟙 + (V×U)` on the snoc functor `F(E,X) = 1+(X×E)` is `𝟙 ⊕ (V × U)`. The two composition laws of
`code_thin_condition`'s calc are stated for any relations `V`, `W`, `U`.
Not ported: `Q_eq`, `U_eq`, `R_eq`, `prefixR_eq`, `size_cata`, `code_thin_step1` (definitions here, a syntactic
identity); `code_thin_step3` (needs `decode_prefix`, an induction on the fold `decode`); `code_thin_step5` (`size`
over `Nat` costs, the prelude `plus` wraps); `code_thin_condition` (blocked by steps 3 and 5); `code_disj`
(`extend` and denotation lemmas of `cat`/`snoc`/`at`); `code_branch` (`thin`, `powerRel`); `code_prog`
(`reduce` is a host list function); `code_laws` (`mu` over an abstract functor); `mem_reduce`, `run_compress`,
`run_cuts` (host values). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {A B C D G : Obj}

/-- companion (9.4.1a) `code-thin` (p.134), Freyd.Alg.RelSet.Code.code_thin_step2: the second step's reason "the
    bifunctor `F` preserves composition", `F(U,V) F(W) = F(U,VW)`, one step per relator, `+` then `×`. -/
theorem codeThinStep2 (V : A ⟶ B) (W : B ⟶ C) (U : D ⟶ G) :
    ((𝟙 : Obj.one ⟶ Obj.one) ⊕ (V × U)) ≫ (𝟙 ⊕ (W × 𝟙)) = (𝟙 ⊕ ((V ≫ W) × U)) :=
  calc ((𝟙 : Obj.one ⟶ Obj.one) ⊕ (V × U)) ≫ (𝟙 ⊕ (W × 𝟙)) = ((𝟙 ≫ 𝟙) ⊕ ((V × U) ≫ (W × 𝟙))) := by
        rel_step [] (sumRelator.map_comp (α := Obj.one) (β := Obj.one) (γ := Obj.one) 𝟙 𝟙 (V × U) (W × 𝟙))
    _ = (𝟙 ⊕ ((V ≫ W) × U)) := by rel_step [] (Core.BiRelator.prod.map_comp V W U 𝟙)

/-- companion (9.4.1a) `code-thin` (p.134), Freyd.Alg.RelSet.Code.code_thin_step4: the fourth step's reason "`F`
    preserves composition", `F(V) F(U,W) = F(U,VW)`, one step per relator, `+` then `×`. -/
theorem codeThinStep4 (V : A ⟶ B) (W : B ⟶ C) (U : D ⟶ G) :
    ((𝟙 : Obj.one ⟶ Obj.one) ⊕ (V × 𝟙)) ≫ (𝟙 ⊕ (W × U)) = (𝟙 ⊕ ((V ≫ W) × U)) :=
  calc ((𝟙 : Obj.one ⟶ Obj.one) ⊕ (V × 𝟙)) ≫ (𝟙 ⊕ (W × U)) = ((𝟙 ≫ 𝟙) ⊕ ((V × 𝟙) ≫ (W × U))) := by
        rel_step [] (sumRelator.map_comp (α := Obj.one) (β := Obj.one) (γ := Obj.one) 𝟙 𝟙 (V × 𝟙) (W × U))
    _ = (𝟙 ⊕ ((V ≫ W) × U)) := by rel_step [] (Core.BiRelator.prod.map_comp V W 𝟙 U)

end Rel.Programs.Aop
