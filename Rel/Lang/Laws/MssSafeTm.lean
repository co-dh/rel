module public import Rel.Lang.Laws.MssSafe

public import Rel.Lang.PreludeSuffix @[expose] public section

/-! # `safe` and the segment sum, read through the denotation

`safe ≜ 𝟙 − dom(suffix prefix (𝟙 − dom(sum)))` keeps the lists every segment of which has a sum
(`Tm.safeG_den`); `(𝟙÷∋)E(suffix)E(IN)est(Q)` reads `IN` only at the suffixes of its argument (`Tm.outer_congr`). -/

namespace Rel.Lang
open Rel.Kernel
open Rel.Core.Rel hiding inl inr junc

theorem Prim.den_prefix {B : Obj} : Prim.den (rowOf "prefix") (.arr B) (.arr B) [] = splitDen true B.El := by
  have hs : (rowOf "prefix").sig = ([], .list (.var {} "B"), .list (.var {} "B")) := rfl
  have ho : (rowOf "prefix").objs (.arr B) (.arr B) [] = some [B] := by
    simp [Prim.objs, Prim.vars, hs, Option.orElse, OExp.unify, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == (rowOf "prefix").sym) =
      some ⟨RowCode.prefix, fun σ _ => splitDen true (σ₁ σ).El⟩ := rfl
  unfold Prim.den; simp only [List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos (show _ ∧ _ from ⟨rfl, rfl⟩)]; rfl

theorem Tm.safeG_den (ρ : Val) {B : Obj} (Sum : Tm B.arr B) (xs xs' : B.arr.El) :
    (Tm.id.diff ((Tm.prim domRow : Tm B.arr B.arr).arg
      (Tm.comp (Tm.comp (Tm.prim (rowOf "suffix") : Tm B.arr B.arr) (Tm.prim (rowOf "prefix")))
        (Tm.id.diff ((Tm.prim domRow : Tm B.arr B.arr).arg Sum))))).den ρ xs xs' ↔
      xs = xs' ∧ SumGood (Sum.den ρ) xs := by
  simp only [Tm.den, Tm.argDen, Prim.den_domRow, Prim.den_suffix, Prim.den_prefix, Core.Rel.diff_apply, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def, splitDen_iff, Bool.false_eq_true, if_false, if_true]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, fun b hb => ?_⟩
    obtain ⟨t, hp, hs⟩ := List.infix_iff_prefix_suffix.1 hb
    refine Classical.byContradiction fun hno => h ⟨rfl, b, ⟨b, ⟨t, hs, hp⟩, rfl, ?_⟩, b, ⟨t, hs, hp⟩, rfl, ?_⟩
    all_goals rintro ⟨-, c, hc, -⟩; exact hno ⟨c, hc⟩
  · rintro ⟨rfl, hg⟩
    refine ⟨rfl, ?_⟩
    rintro ⟨-, b, ⟨b1, ⟨t, ht, hp⟩, rfl, hn⟩, -⟩
    obtain ⟨w, hw⟩ := hg b1 (List.infix_iff_prefix_suffix.2 ⟨t, hp, ht⟩)
    exact hn ⟨rfl, w, hw, hw⟩

/-- The prelude's `sum` over `i64` at the universe `Ut` of its sums, as the program's `sum` call elaborates, its seed
    the one-row table `T`. -/
def Tm.sumTm (T : Tab .one (.atom .i64)) (Ut : Tm (.atom .i64) (.atom .i64)) : Tm (.arr (.atom .i64)) (.atom .i64) :=
  (Tm.call [0] `Rel.Prelude.prelude.sum (some `Rel.Prelude.prelude.sum.conv) []
    (Tm.fold (Tm.ran (Tm.val T)) (Tm.cut2 (arithRow "plus") (Tm.var 0)))).arg Ut

theorem Tm.sumTm_den (ρ : Val) (T : Tab .one (.atom .i64)) (Ut : Tm (.atom .i64) (.atom .i64))
    (hU : ∀ x y, Ut.den ρ x y → x = y) [hc : Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.sum, [], [0], _, _,
      Tm.fold (Tm.ran (Tm.val T)) (Tm.cut2 (arithRow "plus") (Tm.var 0))⟩] :
    (Tm.sumTm T Ut).den ρ = foldDen ((Tm.ran (Tm.val T)).den ρ) (arithDen .i64 Ew.add (Ut.den ρ)) := by
  simp only [Tm.sumTm, Tm.den, Tm.argDen]; rw [hc.has]; simp only [Val.args, Tm.den]
  have hv : Tm.den ⟨(Val.empty.bind 0 (Ut.den ρ)).v, ρ.δ⟩ (Tm.var 0 : Tm (.atom .i64) (.atom .i64)) = Ut.den ρ := rfl
  rw [Tm.cut2_plus_den _ (Tm.var 0) (by rw [hv]; exact hU), hv, Tm.ran_den, Tm.ran_den]
  rfl

end Rel.Lang
