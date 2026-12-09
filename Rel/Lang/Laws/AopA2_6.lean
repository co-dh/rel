import Rel.RepCataDen
import Rel.Lang.Laws.Lambek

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

/-- **The fold equation at the den**: `α μX.(α° φ(X)) = φ(μX.(α° φ(X)))` for any monotone `φ`, as a `.rel` spells
    `⦇h⦈` (`φ X = F(X) h`); `μ` is a fixed point and `α α° = 𝟙` (Lambek: `toEl` and `α` are injective, `toEl` onto). -/
theorem PF.alphaDen_mu (F : PF Obj true) {B : Type} {φ : _root_.Rel (Obj.fix F).El B → _root_.Rel (F.app fun _ => Obj.fix F).El B}
    (hφ : Monotone φ) : F.alphaDen ≫ Core.Rel.mu (fun X => F.alphaDen° ≫ φ X) = φ (Core.Rel.mu fun X => F.alphaDen° ≫ φ X) := by
  have hα : F.alphaDen ≫ F.alphaDen° = 𝟙 _ := Core.Rel.ext fun u u' => by
    refine ⟨fun ⟨_, ⟨s, hs, hy⟩, s', hs', hy'⟩ => ?_, fun h => h ▸ ?_⟩
    · cases hs; cases hs'; exact congrArg _ (F.alpha_injective (hy.symm.trans hy'))
    · obtain ⟨s, rfl⟩ := F.toEl_surj u; exact ⟨_, ⟨s, rfl, rfl⟩, s, rfl, rfl⟩
  conv_lhs => rw [← Core.Rel.mu_fix (φ := fun X => F.alphaDen° ≫ φ X) fun X Y h => Core.Rel.comp_mono le_rfl (hφ h)]
  rw [← Relation.comp_assoc, hα, Relation.eq_comp]

end Rel.Lang
