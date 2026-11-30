import Rel.RepCataDen

/-! # The fold over `fix F` cancels `α` (B&dM §2.6), read as the program elaborates it

`α ⦇h⦈ = F(⦇h⦈) h`: the existence half of the unique fold, whose uniqueness half is `Tm.cataUP_den`
(`Rel/Programs/Aop/A2_6.lean` cites it at `fix(1 + X)` for `addN`, `even`, `geq`). -/

namespace Rel.Lang
open scoped Rel.Core.Rel

/-- **B&dM 2.6, the fold equation**: the program's `⦇h⦈` (`hylo j`, `j` not free in `h`) after `α` is `F(⦇h⦈) h`;
    `hylo_den_foldRel` reads the fold as `foldRel`, whose equation at `α s` is `foldRel_alpha`. -/
theorem Tm.cata_cancel_den {F : PF Obj true} {B : Obj} {h : Tm (F.app fun _ => B) B} {j : Nat} {what : String}
    (hj : h.fv.contains j = false := by decide) (ρ : Val) :
    (Tm.comp (Tm.alpha (A := F.app fun _ => .fix F) F rfl) (Tm.hylo j what (.comp (.comp
      (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl)) (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h))).den ρ =
    (Tm.comp (PF.map PF.tmAlg F fun _ => Tm.hylo j what (.comp (.comp
      (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl)) (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h)) h).den ρ := by
  have mapIff : ∀ (R : Tm (.fix F) B) (s : F.El (Obj.fix F).El) v,
      (PF.map PF.tmAlg F fun _ => R).den ρ (F.toEl s) v ↔ ∃ y, v = F.toEl y ∧ F.mapDen (R.den ρ) s y :=
    fun R s v => ⟨fun hv => let ⟨y, hy⟩ := F.toEl_surj v; ⟨y, hy.symm, (F.map_den R ρ s y).1 (hy ▸ hv)⟩,
      fun ⟨y, hy, hm⟩ => hy ▸ (F.map_den R ρ s y).2 hm⟩
  have e := hylo_den_foldRel (what := what) hj ρ
  funext u b
  refine propext ⟨fun ⟨t, ⟨s, hs, ht⟩, hx⟩ => ?_, fun ⟨v, hv, hh⟩ => ?_⟩
  · subst hs; subst ht
    rw [e] at hx
    obtain ⟨y, hm, hh⟩ := (foldRel_alpha _ s b).1 hx
    exact ⟨F.toEl y, (mapIff _ s _).2 ⟨y, rfl, e ▸ hm⟩, hh⟩
  · obtain ⟨s, rfl⟩ := F.toEl_surj u
    obtain ⟨y, rfl, hm⟩ := (mapIff _ s v).1 hv
    rw [e] at hm
    exact ⟨F.alpha s, ⟨s, rfl, rfl⟩, e ▸ (foldRel_alpha _ s b).2 ⟨y, hm, hh⟩⟩

end Rel.Lang
