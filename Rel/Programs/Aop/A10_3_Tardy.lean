import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Laws of freyd §10.3 (`AOP/A10_3_Tardy.lean`) as Lean declarations

Not restated: `pickBranchLe` (if `P ⊑ H` then `P Y ⊑ H Y`) is `Core.Rel.comp_mono h le_rfl`; `gFn_inl` (10.3a,
p.144, `g ≜ [zero, penalty]`: `inl [Z, P] = Z`) is `Core.Rel.inl_junc`.
Not ported: `R_eq` (a syntactic identity, and `cost` needs signed arithmetic); `penalty_eq_bagPenalty`
(`penalty` needs signed arithmetic); `cost_alg_bmax`, `cost_alg_k`, `k_mono`,
`tardy_mono`, `tardy_tail` (subtraction, multiplication and maximum on signed integers, `F.map` of a relator);
`tardy_branch` (`est_arm₂_le` over `F Unit Job` with `Bag Job`); `run_cands`, `run_chosen`, `run_sched`,
`run_cost` (negative penalties no unsigned `obj` holds). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop.Tardy

variable {A : Obj}

/-- B&dM (10.3c), p.256 (freyd `bagify_cata`, AOP/A10_3_Tardy.lean:235): `bagify = ⦇nil, snag⦈`, the bag of a list is
    the fold placing each element in the bag of the elements before it. -/
theorem bagifyCata : (bagify : A.L ⟶ A.Bag) = ⦇nil ≫ bagify, snag⦈ := calc
  (bagify : A.L ⟶ A.Bag) = 𝟙 ≫ bagify := by rel_step [] (Relation.eq_comp (r := bagify (A := A)))
  _ = ⦇Λ (⊥ : Obj.one ⟶ A) ≫ elems, Row.snoc⦈ ≫ bagify := by rel_step [] (foldLReflect (A := A))
  _ = ⦇(Λ (⊥ : Obj.one ⟶ A) ≫ elems) ≫ bagify, (bagify° × 𝟙) ≫ Row.snoc ≫ bagify⦈ := foldFusion rfl snocBagify
  _ = ⦇nil ≫ bagify, snag⦈ := by rel_step [nil, snoc, snag, cat] (snocRow (A := A))

/-- B&dM p.256 `add` (freyd `AddP`): `(x, a)` to `x` with `a` inserted at any position, the split `x = u ++ v` joined
    back as `u ++ a :: v`; named `insertAny` because `add` is the sum of numbers (plan fork G). -/
def insertAny : A.L × A ⟶ A.L := (cat° × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ cat

/-- B&dM (10.8), p.256, Exercise 10.8 (freyd `bagify_recip_cata`, AOP/A10_3_Tardy.lean:452):
    `[nil, snag] bagify° = F(bagify°) [nil, insertAny]`, so `bagify°` is a fold on bags. -/
theorem bagifyRecipCata :
    ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify° =
      [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, insertAny] := calc
  ([nil ≫ bagify, snag] : Obj.one + (A.Bag × A) ⟶ A.Bag) ≫ bagify°
      = ([(nil ≫ bagify) ≫ bagify°, snag ≫ bagify°] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (Core.Rel.junc_comp (nil (A := Obj.one) ≫ bagify (A := A)) snag bagify°)
  _ = ([nil, snag ≫ bagify°] : Obj.one + (A.Bag × A) ⟶ A.L) := by rel_step [nil] (nilBagifyRecip (A := A))
  _ = ([nil, (bagify° × 𝟙) ≫ Row.snoc ≫ bagify ≫ bagify°] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [snag, snoc, cat] (snocRow (A := A))
  _ = ([nil, (bagify° × 𝟙) ≫ (Row.cat° × 𝟙) ≫ ⟨π₁ ≫ π₁, ⟨π₂, π₁ ≫ π₂⟩ ≫ cons⟩ ≫ Row.cat]
        : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (bagifyRecipSnoc (A := A))
  _ = ([nil, (bagify° × 𝟙) ≫ insertAny] : Obj.one + (A.Bag × A) ⟶ A.L) := by rel_step [insertAny, cat] (catRow (C := A))
  _ = ([inl ≫ [nil, insertAny], (bagify° × 𝟙) ≫ insertAny] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (Core.Rel.inl_junc (nil (A := Obj.one)) (insertAny (A := A)))
  _ = ([inl ≫ [nil, insertAny], (bagify° × 𝟙) ≫ inr ≫ [nil, insertAny]] : Obj.one + (A.Bag × A) ⟶ A.L) :=
      by rel_step [] (Core.Rel.inr_junc (nil (A := Obj.one)) (insertAny (A := A)))
  _ = [inl, (bagify° × 𝟙) ≫ inr] ≫ [nil, insertAny] :=
      by rel_step [] (Core.Rel.junc_comp (inl (A := Obj.one) (B := A.L × A)) (((bagify (A := A))° × 𝟙) ≫ inr)
        (junc (nil (A := Obj.one)) (insertAny (A := A))))

end Rel.Programs.Aop.Tardy
