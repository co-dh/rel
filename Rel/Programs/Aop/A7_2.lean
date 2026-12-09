import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA7_2

namespace Rel.Programs

open scoped Rel.Core.Rel

/-- The prelude's `est(Q)` is the core's `estDen` at the pair test `Q` read on the diagonal, so the `estDen` laws apply. -/
theorem prelude.est_rel_eq {B : Obj} (Q : _root_.Rel B.El B.El) :
    prelude.est.rel Q = Rel.Lang.estDen (fun p p' => p = p' ∧ Q p.1 p.2) := by
  funext xs b
  refine propext ((prelude.est_rel_iff Q xs b).trans (((Rel.Lang.estDen_iff _ xs b).trans ?_).symm))
  refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h ⟨c, hc, hne, hq⟩ => ?_⟩
  · by_cases e : b = c
    · exact .inr e
    · exact .inl (Classical.byContradiction fun hq => h ⟨c, hc, Ne.symm e, fun ⟨_, q⟩ => hq q⟩)
  · exact (h c hc).elim (fun q => hq ⟨rfl, q⟩) fun e => hne e.symm

open Rel.Programs.prelude in
rel_program aopA7_2 where
    theorem greedy(e : 1 ⟶ B, S : A×B ⟶ B, Q : B ⟶ B) if (Q ∪ 𝟙)(Q ∪ 𝟙) ⊑ Q ∪ 𝟙, ⟨π₁, π₂|(Q ∪ 𝟙)⟩ S ⊑ S (Q ∪ 𝟙), dom(Λ(⦇e, S⦈ʳ)) = 𝟙 then ⦇(𝟙÷∋)E(e) elems est(Q), (𝟙÷∋)E(S) elems est(Q)⦈ʳ ⊑ (𝟙÷∋)E(⦇e, S⦈ʳ) elems est(Q) by Rel.Lang.Tm.greedy_den  -- Freyd.Alg.greedy, 07-optimisation.typ:360
    theorem fmapEstCompLeFmapEpsComp(f : [B] ⟶ C, Q : B ⟶ B) : L(est(Q)) f ⊑ L(∋) f by Rel.Lang.Tm.fmapEstCompLeFmapEpsComp_den  -- Freyd.Alg.Fmap_est_comp_le_Fmap_eps_comp, 07-optimisation.typ:340
    theorem distributesOfPres(f : [B] ⟶ B, Q : B ⟶ B) if f°f ⊑ 𝟙, L((Q ∪ 𝟙)°) f ⊑ f (Q ∪ 𝟙)°, dom(Λ(L(∋) f)) = 𝟙 then L(est(Q)) f ⊑ Λ(L(∋) f) elems est(Q) by Rel.Lang.Tm.distributesOfPres_den  -- Freyd.Alg.distributes_of_pres, 07-optimisation.typ:331
    lean theorem fmapEstCompLeFmapEpsComp' {B C : Obj} (f : _root_.Rel B.arr.El C.El) (Q : _root_.Rel B.El B.El) :
        Rel.Lang.listRelator.map (prelude.est.rel Q) ≫ f ≤ Rel.Lang.listRelator.map Rel.Lang.memDen ≫ f := by
      gcongr
      exact fun xs b h => ((prelude.est_rel_iff Q xs b).1 h).1
    lean theorem distributesOfPres' {B : Obj} (f : _root_.Rel B.arr.El B.El) (Q : _root_.Rel B.El B.El)
        (hsim : f° ≫ f ≤ 𝟙 B.El) (hpres : Rel.Lang.listRelator.map (Q° ⊔ 𝟙 _) ≫ f ≤ f ≫ (Q° ⊔ 𝟙 _))
        (hF : dom (Rel.Lang.lamDen (A := B.arr.arr) (Rel.Lang.listRelator.map Rel.Lang.memDen ≫ f) ≫
          Rel.Lang.elemsDen°) = 𝟙 B.arr.arr.El) :
        Rel.Lang.listRelator.map (prelude.est.rel Q) ≫ f ≤
          Rel.Lang.lamDen (A := B.arr.arr) (Rel.Lang.listRelator.map Rel.Lang.memDen ≫ f) ≫ prelude.est.rel Q := by
      simp only [prelude.est_rel_eq] at hF ⊢
      erw [← Rel.Lang.mapDen_eq_listRelator (A := B) (B := B)] at hpres
      erw [← Rel.Lang.mapDen_eq_listRelator (A := B.arr) (B := B)] at hF ⊢
      erw [← Rel.Lang.mapDen_eq_listRelator (A := B.arr) (B := B)]
      refine Rel.Lang.distributesOfPres_core _ f (Q° ⊔ 𝟙 _) (fun b c => ?_) (fun ys c c' h1 h2 => hsim c c' ⟨ys, h1, h2⟩)
        (fun ys ys' c hm hf => hpres ys' c ⟨ys, hm, hf⟩) (fun zs => ?_)
      · rw [Rel.Lang.qtDen_iff]; exact ⟨fun h => h.imp (fun q => ⟨rfl, q⟩) id, fun h => h.imp (fun q => q.2) id⟩
      · obtain ⟨⟨_, s⟩, ⟨_, L, hL, _⟩, _⟩ : dom _ zs zs := by rw [hF]
        exact ⟨L, hL⟩

-- not ported: pres_of_distributes (Freyd.Alg.pres_of_distributes, 07-optimisation.typ:333): states cleanly at the list relator, but its proof builds from `ys' F(R°) ys` the list of two-element sets `[{ys'[t], ys[t]}]` and reads `est` off each; not attempted
-- not ported: mon_thm71_step2, mon_thm71_step3, mon_thm71_step4, pres_iff_conj, pres_iff_distributes, pres_recip_iff (Freyd.Alg.*): `↔` between two inequations; a theorem states one relation formula, and each direction is a rewrite of `F.map` for an arbitrary relator
-- not ported: graph_conj_le_iff_monotone, graph_pres_iff_conj, existsImage_apply, powrel_reading_closed, powrel_reading_reached, powrel_reading_reaches, powerRel_reading (Freyd.Alg.RelSet.*): element quantifiers or `↔` over the RelSet model
-- not ported: plus_distributes_le (Freyd.Alg.RelSet.plus_distributes_le): `Plus` of the RelSet model, no prelude row
-- not ported: powerRel_comp_est (Freyd.Alg.RelSet.powerRel_comp_est): `powerRel` does not elaborate (A5_4)

end Rel.Programs
