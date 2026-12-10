import Rel.Core.Step
import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA7_3_Party

/-! # Laws of AOP `A7_3_Party.lean` (companion `07-optimisation.typ`), in Rel

B&dM §7.3, planning a company party. The rose tree and the rating sum are not in rel, so every law is at a relation `R`
on `[α]` (in the book `R = cost ≤ cost°`) with the list-level premises `(𝟙×R°)cons ⊑ cons R°` and `F(R°)C ⊑ C R°`
(`C = concat`) standing in for `cons_monotonic` and `concat_monotonic`; `R×R` is written `⟨π₁ R, π₂ R⟩`, the product without
the elaborator's definedness guard. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA7_3_Party where
    -- B&dM p.177, first monotonicity claim (`choose = π₁ ∪ π₂`); stronger form: `R` is any relation on `β`
    theorem chooseRMonotonic(R : B ⟶ B) : ⟨π₁ R, π₂ R⟩° (π₁ ∪ π₂) ⊑ (π₁ ∪ π₂) R° by Rel.Lang.Tm.chooseRMonotonic_den  -- Freyd.Alg.RelSet.Party.chooseR_monotonic, 07-optimisation.typ:1306
    lean theorem chooseRMonotonic' {β : Type} (R : _root_.Rel β β) :
        (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))° ≫
            (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd) ≤ (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd) ≫ R° := by
      rintro p b ⟨q, ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩, hb⟩
      rcases hb with rfl | rfl
      · exact ⟨p.1, Or.inl rfl, h1⟩
      · exact ⟨p.2, Or.inr rfl, h2⟩
    -- stronger form: `R` is any relation on `[α]` and `C` any `[[α]] ⟶ [α]`; `g`, `h` rows and `F(R°) C ⊑ C R°` are premises
    theorem branchMonotonic(R : [A] ⟶ [A], g : [A]×[A] ⟶ [A], h : A×[A] ⟶ [A], C : [[A]] ⟶ [A]) if ⟨π₁ R, π₂ R⟩° g ⊑ g R°, (𝟙×R°) h ⊑ h R°, L(R°) C ⊑ C R° then (𝟙×L(⟨π₁ R, π₂ R⟩°)) ((𝟙×(L(g) C)) h) ⊑ ((𝟙×(L(g) C)) h) R° by Rel.Lang.Tm.branchMonotonic_den  -- Freyd.Alg.RelSet.Party.branch_monotonic, 07-optimisation.typ:1271
    -- `𝟙×X` is `rprodMap 𝟙 X`, `⟨π₁ R, π₂ R⟩°` is `(rpair (π₁ R) (π₂ R))°`; `branchMonotonic_core` holds at any relator
    lean theorem branchMonotonic' {A : Obj} (R : _root_.Rel (Obj.arr A).El (Obj.arr A).El)
        (g : _root_.Rel ((Obj.arr A).El × (Obj.arr A).El) (Obj.arr A).El)
        (h : _root_.Rel (A.El × (Obj.arr A).El) (Obj.arr A).El) (C : _root_.Rel (List (Obj.arr A).El) (Obj.arr A).El)
        (hg : (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))° ≫ g ≤ g ≫ R°)
        (hh : Core.Rel.rprodMap (𝟙 A.El) R° ≫ h ≤ h ≫ R°) (hC : Rel.Lang.listRelator.map R° ≫ C ≤ C ≫ R°) :
        Core.Rel.rprodMap (𝟙 A.El)
            (Rel.Lang.listRelator.map (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))°) ≫
            (Core.Rel.rprodMap (𝟙 A.El) (Rel.Lang.listRelator.map g ≫ C) ≫ h) ≤
          (Core.Rel.rprodMap (𝟙 A.El) (Rel.Lang.listRelator.map g ≫ C) ≫ h) ≫ R° :=
      Rel.Lang.branchMonotonic_core _ hg hh hC
    -- stronger form: `R` is any relation, `C` any `[[α]] ⟶ [α]`; `cons_monotonic` and `concat_monotonic` are the premises
    theorem includeMonotonic(R : [A] ⟶ [A], C : [[A]] ⟶ [A]) if (𝟙×R°) cons ⊑ cons R°, L(R°) C ⊑ C R° then (𝟙×L(⟨π₁ R, π₂ R⟩°)) ((𝟙×(L(π₂) C)) cons) ⊑ ((𝟙×(L(π₂) C)) cons) R° by Rel.Lang.Tm.includeMonotonic_den  -- Freyd.Alg.RelSet.Party.include_monotonic, 07-optimisation.typ:1279
    lean theorem includeMonotonic' {A : Obj} (R : _root_.Rel (Obj.arr A).El (Obj.arr A).El)
        (C : _root_.Rel (List (Obj.arr A).El) (Obj.arr A).El)
        (hh : Core.Rel.rprodMap (𝟙 A.El) R° ≫ Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ≤
          Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ≫ R°)
        (hC : Rel.Lang.listRelator.map R° ≫ C ≤ C ≫ R°) :
        Core.Rel.rprodMap (𝟙 A.El)
            (Rel.Lang.listRelator.map (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))°) ≫
            (Core.Rel.rprodMap (𝟙 A.El) (Rel.Lang.listRelator.map (Core.Rel.graph Prod.snd) ≫ C) ≫
              Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2)) ≤
          (Core.Rel.rprodMap (𝟙 A.El) (Rel.Lang.listRelator.map (Core.Rel.graph Prod.snd) ≫ C) ≫
              Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2)) ≫ R° :=
      Rel.Lang.branchMonotonic_core _ (Rel.Lang.prodRConvOutr_core R) hh hC
    -- stronger form: `g` is any `[α]×[α] ⟶ [α]` with the `g` row as premise (`g = π₁ ∪ π₂` by `chooseRMonotonic`); `exclude = π₂ F(g) C`
    theorem excludeMonotonic(R : [A] ⟶ [A], g : [A]×[A] ⟶ [A], C : [[A]] ⟶ [A]) if ⟨π₁ R, π₂ R⟩° g ⊑ g R°, L(R°) C ⊑ C R° then (𝟙×L(⟨π₁ R, π₂ R⟩°)) (π₂ L(g) C) ⊑ (π₂ L(g) C) R° by Rel.Lang.Tm.excludeMonotonic_den  -- Freyd.Alg.RelSet.Party.exclude_monotonic, 07-optimisation.typ:1281
    lean theorem excludeMonotonic' {A : Obj} (R : _root_.Rel (Obj.arr A).El (Obj.arr A).El)
        (g : _root_.Rel ((Obj.arr A).El × (Obj.arr A).El) (Obj.arr A).El) (C : _root_.Rel (List (Obj.arr A).El) (Obj.arr A).El)
        (hg : (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))° ≫ g ≤ g ≫ R°)
        (hC : Rel.Lang.listRelator.map R° ≫ C ≤ C ≫ R°) :
        Core.Rel.rprodMap (𝟙 A.El)
            (Rel.Lang.listRelator.map (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))°) ≫
            (Core.Rel.graph Prod.snd ≫ Rel.Lang.listRelator.map g ≫ C) ≤
          (Core.Rel.graph Prod.snd ≫ Rel.Lang.listRelator.map g ≫ C) ≫ R° :=
      Rel.Lang.excludeMonotonic_core _ hg hC
    -- `party-mono` at the base functor `𝟙×F(-)` of the rose tree, `S = ⟨include, exclude⟩`, `g = π₁ ∪ π₂`
    theorem partyMono(R : [A] ⟶ [A], C : [[A]] ⟶ [A]) if (𝟙×R°) cons ⊑ cons R°, L(R°) C ⊑ C R° then (𝟙×L(⟨π₁ R, π₂ R⟩°)) ⟨(𝟙×(L(π₂) C)) cons, π₂ L(π₁ ∪ π₂) C⟩ ⊑ ⟨(𝟙×(L(π₂) C)) cons, π₂ L(π₁ ∪ π₂) C⟩ ⟨π₁ R, π₂ R⟩° by Rel.Lang.Tm.partyMono_den  -- Freyd.Alg.RelSet.Party.party_mono, 07-optimisation.typ:1230
    lean theorem partyMono' {A : Obj} (R : _root_.Rel (Obj.arr A).El (Obj.arr A).El)
        (C : _root_.Rel (List (Obj.arr A).El) (Obj.arr A).El)
        (hh : Core.Rel.rprodMap (𝟙 A.El) R° ≫ Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ≤
          Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2) ≫ R°)
        (hC : Rel.Lang.listRelator.map R° ≫ C ≤ C ≫ R°) :
        Core.Rel.rprodMap (𝟙 A.El)
            (Rel.Lang.listRelator.map (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))°) ≫
            Core.Rel.rpair
              (Core.Rel.rprodMap (𝟙 A.El) (Rel.Lang.listRelator.map (Core.Rel.graph Prod.snd) ≫ C) ≫
                Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2))
              (Core.Rel.graph Prod.snd ≫ Rel.Lang.listRelator.map (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd) ≫ C) ≤
          Core.Rel.rpair
              (Core.Rel.rprodMap (𝟙 A.El) (Rel.Lang.listRelator.map (Core.Rel.graph Prod.snd) ≫ C) ≫
                Core.Rel.graph (fun q : A.El × List A.El => q.1 :: q.2))
              (Core.Rel.graph Prod.snd ≫ Rel.Lang.listRelator.map (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd) ≫ C) ≫
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ R) (Core.Rel.graph Prod.snd ≫ R))° :=
      Rel.Lang.pairMonotonic_core (includeMonotonic' R C hh hC)
        (Rel.Lang.excludeMonotonic_core _ (chooseRMonotonic' R) hC)
    -- `party_absorb` at `⦇S⦈ choose`: stronger form, `X` is any `α ⟶ [α]×[α]` (the fold `⦇S⦈`); the premise is the book's totality of `Λ`
    -- Freyd.Alg.RelSet.Party.party_absorb, 07-optimisation.typ:1243
    lean theorem partyAbsorb' {A B : Obj} (R0 : _root_.Rel A.El (B.El × B.El)) (h1 : Eq (α := _root_.Rel A.El A.El) (Eq ⊓ Relation.Comp (β := List (B.El × B.El)) (@Lang.lamDen A (B.prod B) R0) (Relation.Comp (β := { l : List (B.El × B.El) // List.Pairwise (ordVia (B.prod B).ElK (B.El × B.El)) l }) (@Lang.elemsDen (B.prod B))° (Relation.Comp (β := List (B.El × B.El)) (@Lang.elemsDen (B.prod B)) (@Lang.lamDen A (B.prod B) R0)°))) Eq) : Eq (α := _root_.Rel A.El { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) (Relation.Comp (β := List (B.El × B.El)) (@Lang.lamDen A (B.prod B) R0) (Relation.Comp (β := { l : List (B.El × B.El) // List.Pairwise (ordVia (B.prod B).ElK (B.El × B.El)) l }) (@Lang.elemsDen (B.prod B))° (Relation.Comp (β := List B.El) (@Lang.lamDen (B.prod B).set B (Relation.Comp (β := List (B.El × B.El)) (@Lang.elemsDen (B.prod B)) (@Lang.memDen (B.prod B) ≫ (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd)))) (@Lang.elemsDen B)°))) (Relation.Comp (β := List B.El) (@Lang.lamDen A B (R0 ≫ (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd))) (@Lang.elemsDen B)°) := calc
        (Relation.Comp (β := (B.prod B).arr.El) (@Lang.lamDen A (B.prod B) R0) (Relation.Comp (β := (B.prod B).set.El) (@Lang.elemsDen (B.prod B))° (Relation.Comp (β := B.arr.El) (@Lang.lamDen (B.prod B).set B (Relation.Comp (β := (B.prod B).arr.El) (@Lang.elemsDen (B.prod B)) (@Lang.memDen (B.prod B) ≫ (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd)))) (@Lang.elemsDen B)°)) : _root_.Rel A.El { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l })
        _ = (Relation.Comp (β := B.arr.El) (@Lang.lamDen A B (R0 ≫ (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd))) (@Lang.elemsDen B)° : _root_.Rel A.El { l : List B.El // List.Pairwise (ordVia B.ElK B.El) l }) := by rel_step [] (absorption.rel (A := A) (B := B.prod B) (C := B) R0 (Core.Rel.graph Prod.fst ⊔ Core.Rel.graph Prod.snd) (by rel_step [] h1))
    -- `Λ` is `lamDen` and `E(T)` is `EDen T`; `dom(Λ(X)) = 𝟙` gives `lamDen_absorb` its list at every point
    -- `f` is any simple relation (the book's map `f`); `est(Q)` is `est(Q ∪ 𝟙)`, so no `𝟙 ⊑ Q`
    theorem graphLeLamEst(f : A ⟶ B, Q : B ⟶ B) if f°f ⊑ 𝟙, dom(Λ(f)) = 𝟙 then f ⊑ Λ(f) elems est(Q) by Rel.Lang.Tm.graphLeLamEst_den  -- Freyd.Alg.RelSet.graph_le_Λ_est, 07-optimisation.typ:1391
    lean theorem graphLeLamEst' {A B : Obj} (f : _root_.Rel A.El B.El) (Q : _root_.Rel B.El B.El) (hs : f° ≫ f ≤ 𝟙 B.El)
        (h : dom (Rel.Lang.lamDen (B := B) f) = 𝟙 A.El) : f ≤ Rel.Lang.lamDen (B := B) f ≫ prelude.est.rel (X0 := B) Q :=
      fun b c hbc => by
        obtain ⟨⟨_, ys⟩, ⟨_, hl⟩, _⟩ : dom _ b b := by rw [h]
        obtain ⟨-, hy⟩ := (Rel.Lang.lamDen_iff _ _ _).1 hl
        exact ⟨ys, hl, (prelude.est_rel_iff Q ys c).2 ⟨(hy c).2 hbc, fun a ha => .inr (hs c a ⟨b, hbc, (hy a).1 ha⟩)⟩⟩

-- not ported: cost_eq (07-optimisation.typ:1083), R_eq (:1088), include_eq (:1097), exclude_eq (:1101), party_eq (:1109): the point-free form is the definition itself (`cost ≜ F(r) sum`, `R ≜ cost ≤ cost°`, `include ≜ (𝟙×(F(π₂)concat))cons`, `exclude ≜ π₂F(choose)concat`; Rel/Programs/Party.lean states them as definitions), a syntactic identity here
-- not ported: concat_monotonic (07-optimisation.typ:1312), cons_monotonic (:1316): `cost` is a sum, and rel has no additive law for `sum`/`plus` over fixed-width atoms (an addition wraps); both appear as the premises `F(R°) C ⊑ C R°`, `(𝟙×R°) cons ⊑ cons R°` of the theorems above
-- not ported: party_laws (07-optimisation.typ:1115): the fold `⦇S⦈` runs over the rose tree, a recursive datatype rel does not have (Rel/Programs/Party.lean replaces it by `hylo(⟨𝟙, kids⟩, S)` at one concrete forest), and its greedy step has no hylo form proved; the rows it consumes (`party_mono`, `party_absorb`, `graph_le_Λ_est`) are above
-- not ported: exStaff_ratings (07-optimisation.typ:1122): `tree(snd)` over a `Rose (Char × Int)` literal, host data and no rose tree
-- not ported: party_example_costs (07-optimisation.typ:1149), party_listrr_example (:1197): `decide` on `Int` list literals through the host `costFn`; the same totals are the `check`s of Rel/Programs/Party.lean (`check root c max = {(a,17)}`)
-- not ported: party_list_choose_example (07-optimisation.typ:1172), run_best (:1145), run_kept (:1129), run_kept_b (:1133), run_kept_c (:1137): element quantifiers and host `List`/`Rose` values (`kept`, `best` are Lean functions), see Rel/Programs/Party.lean for the relational run

end Rel.Programs
