module

public import Rel.Lang.Laws.Map
public import Rel.Lang.Laws.FoldUP
public import Rel.Lang.PreludeOplus
public import Rel.Lang.PreludeRows

@[expose] public section

/-! # Laws of freyd §10.4 `AOP/A10_4_Tex.lean`, on the concrete core

`ranArg_den` reads `ran(e)` as a seed (AopA6_2, AopA7_7_Filter). The fusion laws are point-free: `foldRFusion` (Prog) and
`Rel.Programs.Aop.texFusionCondition`, `texGreedy` (companion (10.4b), (10.4c)). -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `ran(e)` as a seed: `ran(e) a w` iff `a = w` and `w` is an image of `e`. -/
theorem ranArg_den {A B : Obj} (ρ : Val) (e : Tm A B) (a w : Obj.El B) :
    ((Tm.prim ranRow).arg e).den ρ a w ↔ a = w ∧ ∃ m, e.den ρ m a := by
  show Prim.den ranRow _ _ [⟨_, _, e.den ρ⟩] a w ↔ _
  rw [Prim.den_ranRow]
  simp only [Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, Function.flip_def]
  constructor
  · rintro ⟨rfl, m, h, -⟩; exact ⟨rfl, m, h⟩
  · rintro ⟨rfl, m, h⟩; exact ⟨rfl, m, h, h⟩

end Rel.Lang
