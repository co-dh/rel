import Rel.Lang.Laws.FoldUP

/-! # Catamorphism laws of freyd §5.5 `AOP/A5_5.lean`, at the list datatype, on the concrete core

freyd's `InitialAlgebra F` is the left-fold list (`α = [nil, snoc]`, `F X = 1 + X × A`); its relational catamorphism
`⦇R⦈` is the prelude's `⦇[e, S]⦈` (`Tm.fold (Tm.ran e) S`), `R = [e, S]`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding id comp recip inter union zero le inl inr junc

/-- (5.12) at `X := ⦇R⦈`, the converse of `Tm.foldUP_den`: `⦇[e,S]⦈` satisfies its own defining equation
    (`α ≫ ⦇R⦈ = F(⦇R⦈) ≫ R`, read through `α° `). -/
theorem Tm.fold_cancel_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod V E) V} (ρ : Val) :
    (Tm.fold (Tm.ran e) S).den ρ = (Tm.join (.comp (Tm.closedNil E).conv e)
      (.comp (.comp (.prim (rowOf "unsnoc")) (.pair (.comp .outl (Tm.fold (Tm.ran e) S)) (.comp .outr .id))) S)).den ρ := by
  have h := ((foldUP (E := E) (V := V) ((Tm.ran e).den ρ) (S.den ρ) _).2 rfl)
  simpa only [foldStep, ↓foldSeed_den, ↓pairComp_den, Tm.den, Prim.den_unsnoc, Core.Rel.comp_assoc] using h

/-- Fusion (B&dM 2.x, (5.14) at lists): `⦇[e,f]⦈ T = ⦇[e',g]⦈` when `[e,f] T = (𝟙+T×𝟙) [e',g]`. -/
theorem Tm.fold_fusion_den {E V W : Obj} {e : Tm .one V} {f : Tm (.prod V E) V} {e' : Tm .one W}
    {g : Tm (.prod W E) W} {T : Tm V W} (ρ : Val) (he : (Tm.comp e T).den ρ = e'.den ρ)
    (hf : (Tm.comp f T).den ρ = (Tm.comp (Tm.pair (.comp .outl T) (.comp .outr .id)) g).den ρ) :
    (Tm.comp (Tm.fold (Tm.ran e) f) T).den ρ = (Tm.fold (Tm.ran e') g).den ρ := by
  have he' : e.den ρ ≫ T.den ρ = e'.den ρ := he
  have hf' : f.den ρ ≫ T.den ρ = rprodMap (T.den ρ) (𝟙 _) ≫ g.den ρ := by
    have h : f.den ρ ≫ T.den ρ = (Tm.pair (.comp .outl T) (.comp .outr .id)).den ρ ≫ g.den ρ := hf
    rw [pairComp_den] at h; exact h
  show foldDen ((Tm.ran e).den ρ) (f.den ρ) ≫ T.den ρ = foldDen ((Tm.ran e').den ρ) (g.den ρ)
  rw [fold_eq_hylo, fold_eq_hylo]
  refine hyloFusion (foldF E).relator (foldC E) _ _ (T.den ρ) ?_ (foldF E).mem
    (fun R S s h t => (foldF E).mapDen_local R S s h t) (foldWf E)
  refine Core.Rel.ext fun s w => ?_
  rcases s with u | ⟨v, x⟩
  · constructor
    · rintro ⟨v, hv, hT⟩
      obtain ⟨v', -, rfl, b1, hb1, -⟩ := junc_inl.1 hv
      obtain ⟨rfl, m, hm⟩ := (Tm.ran_den' ρ e b1 _).1 hb1
      have := (Iff.of_eq (congrFun (congrFun he' m) w)).1 ⟨_, hm, hT⟩
      exact ⟨.inl u, Core.Rel.sumMap_inl_inl.2 rfl, junc_inl.2 ⟨w, trivial, rfl, w, (Tm.ran_den' ρ e' w w).2 ⟨rfl, m, this⟩, trivial⟩⟩
    · rintro ⟨t, ht, hh⟩
      rcases t with u' | ⟨x', v'⟩
      · obtain ⟨w', -, rfl, b1, hb1, -⟩ := junc_inl.1 hh
        obtain ⟨rfl, m, hm⟩ := (Tm.ran_den' ρ e' b1 _).1 hb1
        obtain ⟨v, hv, hvT⟩ := (Iff.of_eq (congrFun (congrFun he' m) b1)).2 hm
        exact ⟨v, junc_inl.2 ⟨v, trivial, rfl, v, (Tm.ran_den' ρ e v v).2 ⟨rfl, m, hv⟩, trivial⟩, hvT⟩
      · exact (Core.Rel.sumMap_inl_inr ht).elim
  · constructor
    · rintro ⟨v', hv, hT⟩
      obtain ⟨q, hq, hh'⟩ := (Iff.of_eq (congrFun (congrFun hf' (v, x)) w)).1 ⟨v', junc_inr.1 hv, hT⟩
      exact ⟨.inr q, Core.Rel.sumMap_inr_inr.2 hq, junc_inr.2 hh'⟩
    · rintro ⟨t, ht, hh⟩
      rcases t with u' | q
      · exact (Core.Rel.sumMap_inr_inl ht).elim
      · have hq := (Core.Rel.sumMap_inr_inr (R := 𝟙 Unit) (S := rprodMap (T.den ρ) (𝟙 E.El))).1 ht
        obtain ⟨v1, hv1, hT1⟩ := (Iff.of_eq (congrFun (congrFun hf' (v, x)) w)).2 ⟨q, hq, junc_inr.1 hh⟩
        exact ⟨v1, junc_inr.2 hv1, hT1⟩

end Rel.Lang
