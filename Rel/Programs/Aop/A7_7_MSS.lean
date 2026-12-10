import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.EstMap
import Rel.Lang.Laws.AopA7_7_MSS

/-! # Laws of freyd §7.7 (`AOP/A7_7_MSS.lean`, Ex 7.40 the maximum segment sum), in Rel

The program `mss` (`Rel/Programs/Mss.lean`) has the concrete `zero`, `plus`, `≥` on the bounded numbers `N`; here each row
is stated at an arbitrary seed `e : 1 ⟶ β`, step `P` and order `R` (the stronger form: `zero`, `⊤zero ∪ plus`, `≥` are instances),
because `sum`/`plus` at a type variable do not elaborate and at `N` the sums overflow (`mss` guards them with `safe`). -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA7_7_MSS where
    -- Freyd.Alg.RelSet.MSS.mss_mono, 07-optimisation.typ:787: F(R)[e, ⊤e ∪ P] ⊑ [e, ⊤e ∪ P] R, F(R)[e,S] = [e, ⟨π₁,π₂R⟩ S];
    -- the premises are R reflexive on e's values and P monotone (`mss`: `geqRefl`, `plus` monotone)
    theorem mssMono(e : 1 ⟶ B, P : D×B ⟶ B, R : B ⟶ B) if e ⊑ e R, ⟨π₁,π₂R⟩ P ⊑ P R then [e, ⟨π₁,π₂R⟩ (⊤e ∪ P)] ⊑ [e, ⊤e ∪ P] R by Rel.Lang.Tm.mssMono_den
    lean theorem mssMono' {ι δ β : Type} (e : _root_.Rel ι β) (P : _root_.Rel (δ × β) β) (R : _root_.Rel β β)
        (h1 : e ≤ e ≫ R) (h2 : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ R) ≫ P ≤ P ≫ R) :
        Core.Rel.junc e (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ R) ≫ ((⊤ : _root_.Rel (δ × β) ι) ≫ e ⊔ P)) ≤
          Core.Rel.junc e ((⊤ : _root_.Rel (δ × β) ι) ≫ e ⊔ P) ≫ R := by
      rw [Core.Rel.junc_comp]
      refine Core.Rel.junc_mono h1 fun x b ⟨y, hy, hb⟩ => ?_
      rcases hb with ⟨i, -, hi⟩ | hP
      · obtain ⟨c, hc, hR⟩ := h1 i b hi
        exact ⟨c, Or.inl ⟨i, trivial, hc⟩, hR⟩
      · obtain ⟨c, hc, hR⟩ := h2 x b ⟨y, hy, hP⟩
        exact ⟨c, Or.inr hc, hR⟩
    -- Freyd.Alg.RelSet.MSS.mss_step_plus, 07-optimisation.typ:737: Λ(P) est(Q) = P for the map P = plus (the prelude's `estMap`; est(Q) is est(Q ∪ 𝟙))
    lean theorem mssStepPlus' {D B : Obj} (R0 : _root_.Rel (D.El × B.El) B.El) (R1 : _root_.Rel B.El B.El) (h1 : R0° ≫ R0 ≤ Eq) : Relation.Comp (β := List B.El) (@Lang.lamDen (D.prod B) B R0) (@Lang.estDen B (Eq ⊓ (Core.Rel.graph Prod.snd ⊓ Core.Rel.graph Prod.fst ≫ R1) ≫ (Core.Rel.graph Prod.snd ⊓ Core.Rel.graph Prod.fst ≫ R1)°)) = R0 := calc
        (Relation.Comp (β := B.arr.El) (@Lang.lamDen (D.prod B) B R0) (@Lang.estDen B (Eq ⊓ (Core.Rel.graph Prod.snd ⊓ Core.Rel.graph Prod.fst ≫ R1) ≫ (Core.Rel.graph Prod.snd ⊓ Core.Rel.graph Prod.fst ≫ R1)°)) : _root_.Rel (D.El × B.El) B.El)
        _ = (R0 : _root_.Rel (D.El × B.El) B.El) := by rel_step [] (estMap.rel (A := D.prod B) (B := B) R0 R1 (by rel_step [] h1))
    -- `Λ(P) elems` elaborates to `Λ(𝟙) E(P)`; at any order relation `TQ` (est(Q) is `TQ = dom(outr ∩ outl Q)`)
    -- Freyd.Alg.RelSet.MSS.mss_step, 07-optimisation.typ:810: Λ([zero, S]) est(≥) = [zero, Λ(S) est(≥)]; S = ⊤zero ∪ plus gives ⊕ = Λ(S) est(≥)
    theorem mssStep(e : 1 ⟶ B, S : D×B ⟶ B, Q : B ⟶ B) if e°e ⊑ 𝟙 then Λ([e, S]) elems est(Q) = [e, Λ(S) elems est(Q)] by Rel.Lang.Tm.mssStep_den
    lean theorem mssStep' {D B : Obj} (e : _root_.Rel Unit B.El) (S : _root_.Rel (D.prod B).El B.El)
        (TQ : _root_.Rel (B.prod B).El (B.prod B).El) (hs : e° ≫ e ≤ 𝟙 B.El) :
        Rel.Lang.lamDen (A := Obj.one.sum (D.prod B)) (B := Obj.one.sum (D.prod B)) (𝟙 _) ≫
            Rel.Lang.EDen (B := B) (Core.Rel.junc e S) ≫ Rel.Lang.estDen TQ =
          Core.Rel.junc e (Rel.Lang.lamDen (A := D.prod B) (B := D.prod B) (𝟙 _) ≫ Rel.Lang.EDen (B := B) S ≫
            Rel.Lang.estDen TQ) := by
      rw [← Relation.comp_assoc, ← Relation.comp_assoc, Rel.Lang.lamDen_id_EDen, Rel.Lang.lamDen_id_EDen]
      exact Rel.Lang.mssStep_core e S TQ hs
    -- Freyd.Alg.RelSet.MSS.cons_comp_sum, 07-optimisation.typ:732: cons sum = (𝟙×sum) plus, at the right fold sum = ⦇e, P⦈ʳ
    -- (the prelude's left-fold `sum` agrees with it only where the bounded sums do not overflow)
    theorem consCompSum(e : 1 ⟶ B, P : A×B ⟶ B) : cons ⦇e, P⦈ʳ = ⟨π₁,π₂⦇e, P⦈ʳ⟩ P by Rel.Lang.Tm.consCompSum_den
    lean theorem consCompSum' {B V : Obj} (E : _root_.Rel V.El V.El) (P : _root_.Rel (B.prod V).El V.El) :
        Core.Rel.graph (fun q : B.El × List B.El => q.1 :: q.2) ≫ Rel.Lang.foldrDen E P =
          Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Rel.Lang.foldrDen E P) ≫ P :=
      Core.Rel.ext fun ⟨a, xs⟩ w => ⟨fun ⟨_, e, h⟩ => by
          subst e; obtain ⟨u, hu, hs⟩ := (Rel.Lang.foldrDen_cons _ _ a xs w).1 h; exact ⟨(a, u), ⟨rfl, xs, rfl, hu⟩, hs⟩,
        fun ⟨⟨_, u⟩, ⟨e, _, e', hu⟩, hs⟩ => by
          subst e e'; exact ⟨_, rfl, (Rel.Lang.foldrDen_cons _ _ _ _ w).2 ⟨u, hu, hs⟩⟩⟩
    -- Freyd.Alg.RelSet.MSS.prefAlg_comp_sum, 07-optimisation.typ:748: [nil, ⊤nil ∪ cons] sum = F(sum) [zero, ⊤zero ∪ plus],
    -- F(X)[e,S] = [e, ⟨π₁,π₂X⟩ S]; for any entire X with sum's two equations nil X = e and cons X = ⟨π₁,π₂X⟩ P
    theorem prefAlgCompSum(X : [A] ⟶ B, e : 1 ⟶ B, P : A×B ⟶ B) if nil X = e, cons X = ⟨π₁,π₂X⟩ P, dom(X) = 𝟙 then [nil, ⊤nil ∪ cons] X = [e, ⟨π₁,π₂X⟩ (⊤e ∪ P)] by Rel.Lang.Tm.prefAlgCompSum_den
    lean theorem prefAlgCompSum' {A B : Obj} (X : _root_.Rel (List A.El) B.El) (e : _root_.Rel Unit B.El)
        (P : _root_.Rel (A.prod B).El B.El) (h1 : Core.Rel.graph (fun _ : Unit => ([] : List A.El)) ≫ X = e)
        (h2 : Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ≫ X =
          Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ X) ≫ P)
        (h3 : dom (X0 := A.arr) (X1 := B) X = 𝟙 _) :
        Core.Rel.junc (Core.Rel.graph (fun _ : Unit => ([] : List A.El)))
            ((⊤ : _root_.Rel (A.El × List A.El) Unit) ≫ Core.Rel.graph (fun _ : Unit => ([] : List A.El)) ⊔
              Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2)) ≫ X =
          Core.Rel.junc e (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ X) ≫
            ((⊤ : _root_.Rel (A.El × B.El) Unit) ≫ e ⊔ P)) := by
      have h := h3.ge; rw [domDef'] at h
      exact Rel.Lang.prefAlgCompSum_core _ _ X e P h1 h2 (le_inf_iff.1 h).2

-- ported by `Rel/Programs/Mss.lean`: mss_shape (07-optimisation.typ:699) is `mss.proof.toShape`; mss_greedy (:833) is `mss.proof.greedyFold`; mss_prefix_sum (:756) is `mss.proof.toFused`
-- not ported: mss_eq_scan (07-optimisation.typ:682): `语法缺` in freyd; it is `mss.toScan`, owed to Mss.lean (proved there by another agent)
-- not ported: mss_mono_fork (07-optimisation.typ:794): `语法缺` in freyd; its step (composition distributes over ∪) is inside the proof of `mssMono`
-- not ported: scan_pair_comm (07-optimisation.typ:840): the cata-defining equation of `⟨g, Λ(suffix)E(g)⟩` at the scan algebra `k` is `mss.toScan` (Rel/Programs/Mss.lean, Rel/Lang/Laws/MssGreedy.lean), proved there by another agent

end Rel.Programs
