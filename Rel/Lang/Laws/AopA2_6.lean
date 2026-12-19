module public import Rel.RepCataDen
public import Rel.Lang.Laws.Lambek public meta import Rel.RepCataDen public meta import Rel.Lang.Laws.Lambek @[expose] public section

/-! # The fold over `fix F` cancels `α` (B&dM §2.6), read as the program elaborates it

`α ⦇h⦈ = F(⦇h⦈) h`: the existence half of the unique fold, whose uniqueness half is `Tm.cataUP_den`
(`Rel/Programs/Aop/A2_6.lean` cites it at `fix(1 + X)` for `addN`, `even`, `geq`). -/

namespace Rel.Lang
open scoped Rel.Core.Rel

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
/-- **B&dM 2.6, the fold equation**: the program's `⦇h⦈` (`hylo j`, `j` not free in `h`) after `α` is `F(⦇h⦈) h`;
    the hylo is `μX. α° φ(X)` with `φ X = F(X) h`, so `PF.alphaDen_mu` gives it. -/
theorem Tm.cata_cancel_den {F : PF Obj true} {B : Obj} {h : Tm (F.app fun _ => B) B} {j : Nat} {what : String}
    (hj : h.fv.contains j = false := by decide) (ρ : Val) :
    (Tm.comp (Tm.alpha (A := F.app fun _ => .fix F) F rfl) (Tm.hylo j what (.comp (.comp
      (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl)) (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h))).den ρ =
    (Tm.comp (PF.map PF.tmAlg F fun _ => Tm.hylo j what (.comp (.comp
      (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl)) (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h)) h).den ρ := by
  have mapCongr : ∀ (R R' : Tm (.fix F) B) ρ', R'.den ρ' = R.den ρ →
      (PF.map PF.tmAlg F fun _ => R').den ρ' = (PF.map PF.tmAlg F fun _ => R).den ρ := fun R R' ρ' e => by
    funext u v; obtain ⟨s, rfl⟩ := F.toEl_surj u; obtain ⟨y, rfl⟩ := F.toEl_surj v
    rw [propext (F.map_den R' ρ' s y), propext (F.map_den R ρ s y), e]
  have hh : ∀ X : _root_.Rel (Obj.fix F).El B.El, h.den (ρ.bind j X) = h.den ρ := fun X => (h.den_congr _ _ fun i hi => Val.bind_ne fun e => by
    subst e; simp [hi] at hj).1
  have hv : ∀ X : _root_.Rel (Obj.fix F).El B.El, (Tm.var j : Tm (.fix F) B).den (ρ.bind j X) = X := fun X => Val.bind_apply ρ j X rfl rfl
  have hφ : Monotone fun X => (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B)).den (ρ.bind j X) ≫ h.den ρ :=
    fun X Y hXY => Core.Rel.comp_mono (fun u v => by
      obtain ⟨s, rfl⟩ := F.toEl_surj u; obtain ⟨y, rfl⟩ := F.toEl_surj v
      rw [propext (F.map_den _ _ s y), propext (F.map_den _ _ s y), hv, hv]
      exact F.relator.toMonoRelator.map_mono hXY s y) le_rfl
  have hd : (Tm.hylo j what (.comp (.comp (.conv (Tm.alpha (A := F.app fun _ => .fix F) F rfl))
      (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B))) h)).den ρ = Core.Rel.mu fun X =>
      F.alphaDen° ≫ (PF.map PF.tmAlg F fun _ => (.var j : Tm (.fix F) B)).den (ρ.bind j X) ≫ h.den ρ := by
    show Core.Rel.mu _ = _; simp only [Tm.den, hh, Relation.comp_assoc]
  show F.alphaDen ≫ _ = _ ≫ h.den ρ
  rw [hd, PF.alphaDen_mu F hφ, ← hd, mapCongr _ _ _ (hv _)]

end Rel.Lang
