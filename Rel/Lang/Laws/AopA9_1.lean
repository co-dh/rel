module

public import Rel.Lang.Laws.AopS2_10
public import Rel.Lang.Laws.AopA5_5_TypeFunctor

@[expose] public section

/-! # Laws of AOP `A9_1.lean` (companion `09-dynamic.typ`), on the concrete core

`F` is the list relator `F(R) = mapDen R` (`Rel/Lang/Laws/AopA5_5_TypeFunctor.lean`); a freyd `Alg F A` is `[A] ⟶ A`.
`Rel/Programs/Aop/A9_1.lean` states each law as `theorem <name> … by Rel.Lang.Tm.<name>_den`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- Proposition 9.2 (B&dM p.222) at the list relator: `Relator.pres_of_cost` at `listRelator`. -/
theorem Tm.presOfCost_den {A C : Obj} {h : Tm (.arr A) A} {cost : Tm A C} {k : Tm (.arr C) C} {S : Tm C C} (ρ : Val)
    (he : (Tm.dom cost).den ρ = (Tm.id (A := A)).den ρ)
    (hs : (Tm.comp cost.conv cost).den ρ ≤ (Tm.id (A := C)).den ρ)
    (hch : (Tm.comp h cost).den ρ = (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr C)) cost) k).den ρ)
    (hk : (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr C) (.arr C)) S) k).den ρ ≤ (Tm.comp k S).den ρ) :
    (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr A)) (Tm.comp (Tm.comp cost S) cost.conv)) h).den ρ ≤
      (Tm.comp h (Tm.comp (Tm.comp cost S) cost.conv)).den ρ := by
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, mapDen_eq_listRelator] at hs hch hk ⊢
  simp only [Relation.comp_assoc]
  exact Core.listRelator.pres_of_cost (fun a _ e => e ▸ (Tm.entire_of_dom he a).elim fun c hc => ⟨c, hc, hc⟩) hs hch hk

/-- Proposition 9.3 (B&dM p.223) at the list relator: `Relator.pres_in_context` at `listRelator`, `Hc = H°`. -/
theorem Tm.presInContext_den {A B C : Obj} {h : Tm (.arr A) A} {cost : Tm A C} {H : Tm B A} {k : Tm (.arr (.prod C B)) C}
    {S : Tm C C} (ρ : Val)
    (he : (Tm.dom cost).den ρ = (Tm.id (A := A)).den ρ)
    (hs : (Tm.comp cost.conv cost).den ρ ≤ (Tm.id (A := C)).den ρ)
    (hH : (Tm.comp H H.conv).den ρ ≤ (Tm.id (A := B)).den ρ)
    (hch : (Tm.comp h cost).den ρ =
      (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr (.prod C B))) (Tm.pair cost H.conv)) k).den ρ)
    (hk : (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr (.prod C B)) (.arr (.prod C B)))
        (Tm.pair (Tm.comp Tm.outl S) (Tm.outr : Tm (.prod C B) B))) k).den ρ ≤ (Tm.comp k S).den ρ) :
    (Tm.comp (Tm.arg (Tm.prim mapRow : Tm (.arr A) (.arr A))
        (Tm.meet (Tm.comp (Tm.comp cost S) cost.conv) (Tm.comp H.conv H))) h).den ρ ≤
      (Tm.comp h (Tm.comp (Tm.comp cost S) cost.conv)).den ρ := by
  simp only [Tm.den, Tm.argDen, Prim.den_mapRow, mapDen_eq_listRelator] at hs hH hch hk ⊢
  rw [Core.Rel.rpair_snd_eq_rprodMap] at hk
  simp only [Relation.comp_assoc]
  exact Core.listRelator.pres_in_context (fun a _ e => e ▸ (Tm.entire_of_dom he a).elim fun c hc => ⟨c, hc, hc⟩) hs hH hch hk

end Rel.Lang
