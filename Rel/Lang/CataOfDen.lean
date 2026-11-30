module

public import Rel.Lang.Laws.Lambek
public import Rel.Run.Lang.TmGen

@[expose] public section

/-! `Tm.cataOf?` finds a catamorphism body `(α° ≫ F(k)) ≫ h` (`Tm.cataBody`) and returns `h` with the evidence that
    the body is that term (`Tm.mapOf?` matched `F(k)` node by node), so its denotation is `Tm.cataBody_den`'s. -/

namespace Rel.Lang
open scoped Rel.Core.Rel

/-- A `Tm.cataOf?` hit at `fix F`: under `k` bound to `X` the body is one unfolding `hyloStep` of `⦇h⦈`, `h` read at `ρ`
    (`(α° ≫ F(X)) ≫ h`; `h` is free of `k`, so `k` binding `X` does not reach it). -/
theorem Tm.cataOf?_den {k : Nat} {F : PF Obj true} {B : Obj} {b : Tm (.fix F) B} {h : Tm (F.app fun _ => B) B}
    {hs : h.size < b.size ∧ h.fv.contains k = false ∧ HEq b (Tm.cataBody k F h)}
    (c : Tm.cataOf? k (.fix F) B b = some ⟨F, rfl, h, hs⟩) (ρ : Val) (X : Core.Rel (Obj.fix F).El B.El) :
    b.den (ρ.bind k X) = hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => h.den ρ (F.toEl y) b) X := by
  obtain ⟨-, hk, hb⟩ := hs
  cases eq_of_heq hb
  exact Tm.cataBody_den hk ρ X
