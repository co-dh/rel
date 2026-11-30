module

public import Rel.Lang.Laws.Lambek
public import Rel.Run.Lang.TmGen

@[expose] public section

/-! `Tm.cataOf?` finds a catamorphism body `(α° ≫ F(k)) ≫ h` (`Tm.cataBody`) read through wrappers and returns `h`
    with the evidence (`Tm.CataPeel`), so its denotation is `Tm.cataBody_den`'s (`Tm.CataPeel.den`). -/

namespace Rel.Lang
open scoped Rel.Core.Rel

/-- A wrapper read through (`Tm.Peel`) keeps the meaning: a nullary call means its closed body under no variable,
    which is its meaning under any `ρ` (`Tm.den_congr`). -/
theorem Tm.Peel.den {A B : Obj} {t u : Tm A B} (h : Tm.Peel t u) (ρ : Val) : t.den ρ = u.den ρ := by
  induction h with
  | refl => rfl
  | @call _ _ _ b _ hb _ ih =>
    rw [← ih]
    exact (Tm.den_congr b (Val.args [] []) ρ fun i hi => by rw [hb] at hi; cases hi).1

/-- A body read through wrappers at each node (`Tm.CataPeel`) means `cataBody k F h`: `Tm.Peel.den` at each node. -/
theorem Tm.CataPeel.den {k : Nat} {F : PF Obj true} {B : Obj} {h : Tm (F.app fun _ => B) B} {b : Tm (.fix F) B}
    (c : Tm.CataPeel k F h b) (ρ : Val) : b.den ρ = (Tm.cataBody k F h).den ρ := by
  obtain ⟨hb, ha, hc, hc'⟩ := c
  simp only [Tm.cataBody, Tm.den, hb.den ρ, ha.den ρ, hc.den ρ, hc'.den ρ]

/-- A `Tm.cataOf?` hit at `fix F`: under `k` bound to `X` the body is one unfolding `hyloStep` of `⦇h⦈`, `h` read at `ρ`
    (`(α° ≫ F(X)) ≫ h`; `h` is free of `k`, so `k` binding `X` does not reach it). -/
theorem Tm.cataOf?_den {k : Nat} {F : PF Obj true} {B : Obj} {b : Tm (.fix F) B} {h : Tm (F.app fun _ => B) B}
    {hs : h.size < b.size ∧ h.fv.contains k = false ∧ Tm.CataPeel k F h b}
    (c : Tm.cataOf? k (.fix F) B b = some ⟨F, rfl, h, hs⟩) (ρ : Val) (X : Core.Rel (Obj.fix F).El B.El) :
    b.den (ρ.bind k X) = hyloStep F.relator.toMonoRelator (Core.Rel.graph F.alpha)° (fun y b => h.den ρ (F.toEl y) b) X := by
  obtain ⟨-, hk, hb⟩ := hs
  rw [hb.den]
  exact Tm.cataBody_den hk ρ X
