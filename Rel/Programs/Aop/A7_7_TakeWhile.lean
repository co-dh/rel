import Rel.Programs.Prelude
import Rel.Programs.Aop.A5_3
import Rel.Lang.Laws.AopA5_3
import Rel.Lang.Laws.AopA7_7_TakeWhile

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopA5_3 in
rel_program aopA7_7_TakeWhile where
    discNil : A×[A] ⟶ [A] ≜ nil   -- freyd's `⊸ nil`, typed so the mono rows state it at `α×[α]`
    prefC : [A] ⟶ [A] ≜ ⦇nil, nil ∪ cons⦈ʳ   -- freyd's `prefix` on cons lists (the prelude's `prefix` is the same relation, `cat° π₁`)
    -- Stronger form of takewhile_alg_comm / takewhile_alg: `p` is any relation, not only a coreflexive (`⊸ nil` is `nil` at `α×[α]`)
    theorem takewhileAlgComm(p : A ⟶ A) : prefC L(p) = nil°nil ∪ (cons°(𝟙×(prefC L(p)))(⟨π₁ p, π₂⟩cons ∪ nil)) by Rel.Lang.Tm.takewhileAlgComm_den  -- Freyd.Alg.RelSet.GCTakeWhile.takewhile_alg_comm, 07-optimisation.typ:534
    -- Freyd.Alg.RelSet.GCTakeWhile.takewhile_alg, 07-optimisation.typ:528: `takewhileAlgComm` is the premise of `foldrUP`
    theorem takewhileAlg(p : A ⟶ A) : prefC L(p) = ⦇nil, ⟨π₁ p, π₂⟩cons ∪ nil⦈ʳ := calc
      prefC L(p)
        := foldrUP(nil, ⟨π₁ p, π₂⟩cons ∪ nil, prefC L(p))
      ⦇nil, ⟨π₁ p, π₂⟩cons ∪ nil⦈ʳ
    -- takewhile-mono at a generic `Q` for `R°` (stronger form; `Q = R°`, `R = length ≤ length°`, is an instance): premises are what `R°` provides
    theorem takewhileMonoDisc(Q : [A] ⟶ [A]) : ⟨π₁, π₂ Q⟩ discNil ⊑ discNil by Rel.Lang.Tm.takewhileMonoDisc_den  -- Freyd.Alg.RelSet.GCTakeWhile.takewhile_mono_disc, 07-optimisation.typ:592
    theorem takewhileMonoFork(p : A ⟶ A, Q : [A] ⟶ [A]) : ⟨π₁, π₂ Q⟩(⟨π₁ p, π₂⟩cons ∪ discNil) = (⟨π₁ p, π₂ Q⟩cons) ∪ (⟨π₁, π₂ Q⟩discNil) by Rel.Lang.Tm.takewhileMonoFork_den  -- Freyd.Alg.RelSet.GCTakeWhile.takewhile_mono_fork, 07-optimisation.typ:585
    theorem takewhileMonoSlide(p : A ⟶ A, Q : [A] ⟶ [A]) if ⟨π₁, π₂ Q⟩cons ⊑ cons Q then ⟨π₁ p, π₂ Q⟩cons ⊑ ⟨π₁ p, π₂⟩cons Q by Rel.Lang.Tm.takewhileMonoSlide_den  -- Freyd.Alg.RelSet.GCTakeWhile.takewhile_mono_slide, 07-optimisation.typ:596
    -- not ported: takewhile_mono_nil (07-optimisation.typ:470): `nil R° = nil` is the order fact of `R = length ≤ length°` (no universe at `[α]`); at a generic `Q` it is the premise `nil ⊑ nil Q` of takewhileMonoCons
    theorem takewhileMonoCons(p : A ⟶ A, Q : [A] ⟶ [A]) if ⟨π₁, π₂ Q⟩cons ⊑ cons Q, discNil ⊑ discNil Q then ⟨π₁, π₂ Q⟩(⟨π₁ p, π₂⟩cons ∪ discNil) ⊑ (⟨π₁ p, π₂⟩cons ∪ discNil) Q by Rel.Lang.Tm.takewhileMonoCons_den  -- Freyd.Alg.RelSet.GCTakeWhile.takewhile_mono_cons, 07-optimisation.typ:576
    -- F(Q) = [𝟙(1) inl, ⟨π₁𝟙, π₂Q⟩ inr] (A9_4's spelling); `nil°nil ⊑ Q` (Q keeps `[]`) is the nil arm (stronger form of takewhile_mono: `Pres S R°` at any `Q`)
    -- the two premises of `juncMono` in `takewhileMono`: the `inl` arm (`Q` keeps `[]`) and the `inr` arm (the cons step with `discNil ⊑ discNil Q` from `Q` keeping `[]`)
    theorem takewhileMonoNilArm(Q : [A] ⟶ [A]) if hNil : nil°nil ⊑ Q then 𝟙(1) nil ⊑ nil Q := calc
      𝟙(1) nil
        ⊑ := hNil by have hQ0 := h [] [] ⟨(), (Lang.Tm.closedNil_iff ρ () []).2 rfl, by simp only [Lang.Tm.den]; erw [Lang.Prim.den_nilRow]; rfl⟩; simp only [Lang.Tm.den] at hQ0; intro _ w ha; simp only [Lang.Tm.den, Core.Rel.comp_apply] at ha ⊢; erw [Lang.Prim.den_nilRow] at ha ⊢; simp only [Lang.nilDen, Core.Rel.graph] at ha ⊢; obtain ⟨b, hb, _, -, rfl⟩ := ha; exact ⟨b, hb, [], rfl, hQ0⟩
      nil Q
    theorem takewhileMonoConsArm(p : A ⟶ A, Q : [A] ⟶ [A]) if hQ : ⟨π₁, π₂ Q⟩cons ⊑ cons Q, hNil : nil°nil ⊑ Q then ⟨π₁𝟙, π₂ Q⟩ (⟨π₁ p, π₂⟩cons ∪ discNil) ⊑ (⟨π₁ p, π₂⟩cons ∪ discNil) Q := calc
      ⟨π₁𝟙, π₂ Q⟩ (⟨π₁ p, π₂⟩cons ∪ discNil)
        ⊑ := hNil by have hQ0 := h [] [] ⟨(), (Lang.Tm.closedNil_iff ρ () []).2 rfl, by simp only [Lang.Tm.den]; erw [Lang.Prim.den_nilRow]; rfl⟩; simp only [Lang.Tm.den] at hQ0; have hE : Rel.Obj.inst [Rel.QAtomicType.general] σ (Rel.Obj.atom Rel.QAtomicType.general) = Option.rec (Rel.Obj.atom Rel.QAtomicType.general) (fun val => val) (σ.get?Internal 0) := (by cases σ <;> rfl); have hCons := Lang.Tm.takewhileMonoCons_den (p := Lang.Tm.var 0) (Q := Lang.Tm.var 1) ρ ‹_› (fun q w hw => by simp only [Lang.Tm.den, Lang.Tm.nil, Core.Rel.comp_apply] at hw ⊢; erw [Lang.Prim.den_nilRow] at hw ⊢; simp only [Lang.nilDen, Core.Rel.graph] at hw ⊢; subst hw; exact ⟨[], rfl, by convert hQ0⟩); have hCons' := @Eq.subst Rel.Obj (fun E => (Lang.Tm.comp (Lang.Tm.keepFst (Lang.Tm.var 1 : Lang.Tm E.arr E.arr)) (Lang.Tm.twStep (Lang.Tm.var 0 : Lang.Tm E E))).den ρ ≤ (Lang.Tm.comp (Lang.Tm.twStep (Lang.Tm.var 0)) (Lang.Tm.var 1)).den ρ) _ _ hE hCons; simp only [Lang.Tm.den, Lang.Tm.nil, Relation.comp_eq] at hCons' ⊢; erw [Lang.Prim.den_cons, Lang.Prim.den_nilRow] at hCons' ⊢; exact hCons'
      (⟨π₁ p, π₂⟩cons ∪ discNil) Q
    theorem takewhileMono(p : A ⟶ A, Q : [A] ⟶ [A]) if hQ : ⟨π₁, π₂ Q⟩cons ⊑ cons Q, hNil : nil°nil ⊑ Q then [𝟙(1) inl, ⟨π₁𝟙, π₂ Q⟩ inr] [nil, ⟨π₁ p, π₂⟩cons ∪ discNil] ⊑ [nil, ⟨π₁ p, π₂⟩cons ∪ discNil] Q := calc
      [𝟙(1) inl, ⟨π₁𝟙, π₂ Q⟩ inr] [nil, ⟨π₁ p, π₂⟩cons ∪ discNil]
        = := juncComp(𝟙(1) inl, ⟨π₁𝟙, π₂ Q⟩ inr, [nil, ⟨π₁ p, π₂⟩cons ∪ discNil])
      [𝟙(1) inl [nil, ⟨π₁ p, π₂⟩cons ∪ discNil], ⟨π₁𝟙, π₂ Q⟩ inr [nil, ⟨π₁ p, π₂⟩cons ∪ discNil]]
        = := u1Junc(nil, ⟨π₁ p, π₂⟩cons ∪ discNil) by simp only [Lang.Tm.den, Relation.comp_assoc]; erw [Core.Rel.inl_junc]
      [𝟙(1) nil, ⟨π₁𝟙, π₂ Q⟩ inr [nil, ⟨π₁ p, π₂⟩cons ∪ discNil]]
        = := u2Junc(nil, ⟨π₁ p, π₂⟩cons ∪ discNil) by simp only [Lang.Tm.den, Relation.comp_assoc]; erw [Core.Rel.inr_junc]
      [𝟙(1) nil, ⟨π₁𝟙, π₂ Q⟩ (⟨π₁ p, π₂⟩cons ∪ discNil)]
        ⊑ := juncMono(𝟙(1) nil, nil Q, ⟨π₁𝟙, π₂ Q⟩ (⟨π₁ p, π₂⟩cons ∪ discNil), (⟨π₁ p, π₂⟩cons ∪ discNil) Q)
      [nil Q, (⟨π₁ p, π₂⟩cons ∪ discNil) Q]
        = := juncComp(nil, ⟨π₁ p, π₂⟩cons ∪ discNil, Q)
      [nil, ⟨π₁ p, π₂⟩cons ∪ discNil] Q
    -- takewhile_simple at a generic `Q` for `R°`: the prefixes of one list that `Q ∪ 𝟙` orders both ways are equal (`R = length ≤ length°` gives it, no coreflexive `p` needed)
    theorem takewhileSimple(p : A ⟶ A, Q : [A] ⟶ [A]) if ((prefC L(p))° (prefC L(p))) ∩ ((Q ∪ 𝟙) ∩ (Q ∪ 𝟙)°) ⊑ 𝟙 then (Λ(prefC L(p)) elems est(Q))° (Λ(prefC L(p)) elems est(Q)) ⊑ 𝟙 by Rel.Lang.Tm.takewhileSimple_den  -- Freyd.Alg.RelSet.GCTakeWhile.takewhile_simple, 07-optimisation.typ:672
    -- the mono rows as a `.rel` spells them: `cons` the graph of `::`, `⟨π₁ p, π₂ Q⟩` an `rpair` of `graph` projections
    lean theorem takewhileMonoDisc' {A : Obj} (Q : _root_.Rel (List A.El) (List A.El)) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫ aopA7_7_TakeWhile.discNil.rel ≤
          aopA7_7_TakeWhile.discNil.rel (X0 := A) :=
      fun _ _ ⟨_, _, h⟩ => h
    lean theorem takewhileMonoSlide' {A : Obj} (p : _root_.Rel A.El A.El) (Q : _root_.Rel (List A.El) (List A.El))
        (hQ : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≤
          (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≫ Q) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≤
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
            Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≫ Q := by
      rintro ⟨x, u⟩ w ⟨⟨a, u'⟩, ⟨⟨b, hb, hp⟩, c, hc, hq⟩, rfl⟩
      subst b c
      obtain ⟨_, rfl, hv⟩ := hQ (a, u) (a :: u') ⟨(a, u'), ⟨rfl, _, rfl, hq⟩, rfl⟩
      exact ⟨_, ⟨(a, u), ⟨⟨x, rfl, hp⟩, rfl⟩, rfl⟩, hv⟩
    lean theorem takewhileMonoCons' {A : Obj} (p : _root_.Rel A.El A.El) (Q : _root_.Rel (List A.El) (List A.El))
        (hQ : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≤
          (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≫ Q)
        (hN : aopA7_7_TakeWhile.discNil.rel (X0 := A) ≤ aopA7_7_TakeWhile.discNil.rel ≫ Q) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ aopA7_7_TakeWhile.discNil.rel) ≤
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ aopA7_7_TakeWhile.discNil.rel) ≫ Q := by
      rintro ⟨x, u⟩ w ⟨⟨y, u'⟩, ⟨hy, c, hc, hq⟩, ⟨⟨a, v⟩, ⟨⟨b, hb, hp⟩, hv⟩, rfl⟩ | h⟩
      · have hy : y = x := hy; have hv : v = u' := hv
        subst y c b v
        obtain ⟨_, rfl, hv⟩ := hQ (a, u) (a :: u') ⟨(a, u'), ⟨rfl, _, rfl, hq⟩, rfl⟩
        exact ⟨_, .inl ⟨(a, u), ⟨⟨_, rfl, hp⟩, rfl⟩, rfl⟩, hv⟩
      · have hy : y = x := hy
        subst y c
        obtain rfl : w = [] := h
        obtain ⟨v, hv, hq'⟩ := hN (x, u) [] rfl
        exact ⟨v, .inr hv, hq'⟩
    lean theorem takewhileMonoNilArm' {A : Obj} (Q : _root_.Rel (List A.El) (List A.El))
        (hNil : (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El))° ≫ Rel.Lang.nilDen ≤ Q) :
        𝟙 Obj.one.El ≫ (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El)) ≤ Rel.Lang.nilDen ≫ Q := by
      rintro _ _ ⟨_, rfl, rfl⟩; exact ⟨[], rfl, hNil [] [] ⟨(), rfl, rfl⟩⟩
    lean theorem takewhileMonoConsArm' {A : Obj} (p : _root_.Rel A.El A.El) (Q : _root_.Rel (List A.El) (List A.El))
        (hQ : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≤
          (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≫ Q)
        (hNil : (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El))° ≫ Rel.Lang.nilDen ≤ Q) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 A.El) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ aopA7_7_TakeWhile.discNil.rel) ≤
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ aopA7_7_TakeWhile.discNil.rel) ≫ Q := by
      rw [Relation.comp_eq]
      refine aopA7_7_TakeWhile.takewhileMonoCons' p Q hQ fun _ w h => ?_
      obtain rfl : w = [] := h
      exact ⟨[], rfl, hNil [] [] ⟨(), rfl, rfl⟩⟩
    lean theorem takewhileMono' {A : Obj} (p : _root_.Rel A.El A.El) (Q : _root_.Rel (List A.El) (List A.El))
        (hQ : Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≤
          (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ≫ Q)
        (hNil : (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El))° ≫ Rel.Lang.nilDen ≤ Q) :
        Core.Rel.junc (𝟙 Obj.one.El ≫ Core.Rel.inl)
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ 𝟙 A.El) (Core.Rel.graph Prod.snd ≫ Q) ≫ Core.Rel.inr) ≫
          Core.Rel.junc Rel.Lang.nilDen (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ aopA7_7_TakeWhile.discNil.rel) ≤
        Core.Rel.junc Rel.Lang.nilDen (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ aopA7_7_TakeWhile.discNil.rel) ≫ Q := by
      rw [Core.Rel.sumMap_junc, Core.Rel.junc_comp]
      exact Core.Rel.junc_mono (aopA7_7_TakeWhile.takewhileMonoNilArm' Q hNil)
        (aopA7_7_TakeWhile.takewhileMonoConsArm' p Q hQ hNil)
    lean theorem takewhileAlgComm' {A : Obj} (p : _root_.Rel A.El A.El) :
        aopA7_7_TakeWhile.prefC.rel ≫ Rel.Lang.listRelator.map p =
          (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El))° ≫ Rel.Lang.nilDen ⊔
            (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2)° ≫
              Core.Rel.rprodMap (𝟙 _) (aopA7_7_TakeWhile.prefC.rel ≫ Rel.Lang.listRelator.map p) ≫
                (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
                  (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ (Rel.Lang.nilDen : _root_.Rel (Obj.prod A (.arr A)).El _)) := by
      have hT : ∀ v : List A.El, (∃ a, (𝟙 _ ⊓ (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El))° ≫ Rel.Lang.nilDen) a v) ↔ v = [] :=
        fun v => ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨v, rfl, (), h, h⟩⟩
      have h := Rel.Lang.twPrefix_fix (P := p) hT hT (Spre := Rel.Lang.nilDen ⊔ Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2)
        (S' := Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
                  (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ (Rel.Lang.nilDen : _root_.Rel (Obj.prod A (.arr A)).El _))
        (fun _ _ _ => Iff.rfl)
        (fun x u w => ⟨by rintro (⟨⟨a, u'⟩, ⟨⟨_, rfl, hp⟩, hu⟩, rfl⟩ | h); exacts [.inl ⟨a, hp, by rw [show u' = u from hu]⟩, .inr h],
          by rintro (⟨a, hp, rfl⟩ | h); exacts [.inl ⟨(a, u), ⟨⟨x, rfl, hp⟩, rfl⟩, rfl⟩, .inr h]⟩)
      simp only [← Rel.Lang.mapDen_eq_listRelator]
      delta aopA7_7_TakeWhile.prefC.rel
      conv_lhs => rw [← h]
      delta Rel.Lang.foldrStep; congr 1
      refine Core.Rel.ext fun u w => ⟨?_, ?_⟩
      · rintro ⟨_, ⟨rfl, rfl⟩, c, -, rfl, d, ⟨-, _, -, hc⟩, -⟩
        exact ⟨(), rfl, hc⟩
      · rintro ⟨_, rfl, rfl⟩
        exact ⟨[], ⟨rfl, rfl⟩, [], trivial, rfl, [], ⟨rfl, (), rfl, rfl⟩, trivial⟩
    lean theorem takewhileAlg' {A : Obj} (p : _root_.Rel A.El A.El) :
        aopA7_7_TakeWhile.prefC.rel ≫ Rel.Lang.listRelator.map p =
          Rel.Lang.foldrDen (𝟙 _ ⊓ (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List A.El))° ≫ Rel.Lang.nilDen)
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ (Rel.Lang.nilDen : _root_.Rel (Obj.prod A (.arr A)).El _)) :=
      prelude.foldrUP' (A := A) (B := .arr A) Rel.Lang.nilDen _ _ (by
        have hn : (prelude.nil.rel : _root_.Rel Obj.one.El (List A.El)) = Rel.Lang.nilDen := Core.Rel.ext fun a v => by
          delta prelude.nil.rel; rw [Rel.Lang.lamDen_iff]
          exact ⟨fun ⟨_, h⟩ => List.eq_nil_iff_forall_not_mem.2 fun b hb => (h b).1 hb, fun h => by subst h; exact ⟨.nil, fun b => ⟨nofun, nofun⟩⟩⟩
        rw [hn]; exact aopA7_7_TakeWhile.takewhileAlgComm' p)
    lean theorem takewhileMonoFork' {A : Obj} (p : _root_.Rel A.El A.El) (Q : _root_.Rel (List A.El) (List A.El)) :
        Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫
            (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔ aopA7_7_TakeWhile.discNil.rel) =
          Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ p) (Core.Rel.graph Prod.snd ≫ Q) ≫
              (Core.Rel.graph fun q : A.El × List A.El => q.1 :: q.2) ⊔
            Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ Q) ≫ aopA7_7_TakeWhile.discNil.rel := by
      refine Core.Rel.ext fun ⟨x, u⟩ w => ⟨?_, ?_⟩
      · rintro ⟨⟨y, u'⟩, ⟨hy, c, hc, hq⟩, ⟨⟨a, v⟩, ⟨⟨b, hb, hp⟩, hv⟩, rfl⟩ | h⟩
        · have hy : y = x := hy; have hv : v = u' := hv
          subst y c b v
          exact .inl ⟨(a, u'), ⟨⟨x, rfl, hp⟩, u, rfl, hq⟩, rfl⟩
        · exact .inr ⟨(y, u'), ⟨hy, c, hc, hq⟩, h⟩
      · rintro (⟨⟨a, v⟩, ⟨⟨b, hb, hp⟩, c, hc, hq⟩, rfl⟩ | ⟨b, hb, h⟩)
        · subst b c
          exact ⟨(x, v), ⟨rfl, u, rfl, hq⟩, .inl ⟨(a, v), ⟨⟨x, rfl, hp⟩, rfl⟩, rfl⟩⟩
        · exact ⟨b, hb, .inr h⟩
    lean theorem takewhileSimple' {A : Obj} (p : _root_.Rel A.El A.El) (Q : _root_.Rel (Obj.arr A).El (Obj.arr A).El)
        (h : (aopA7_7_TakeWhile.prefC.rel (X0 := A) ≫ Rel.Lang.listRelator.map p)° ≫
              (aopA7_7_TakeWhile.prefC.rel ≫ Rel.Lang.listRelator.map p) ⊓ ((Q ⊔ 𝟙 _) ⊓ (Q ⊔ 𝟙 _)°) ≤ 𝟙 _) :
        ((Rel.Lang.lamDen (A := .arr A) (B := .arr A) (aopA7_7_TakeWhile.prefC.rel ≫ Rel.Lang.listRelator.map p) ≫ Rel.Lang.elemsDen°) ≫
            (Rel.Lang.elemsDen ≫ prelude.est.rel Q))° ≫
          ((Rel.Lang.lamDen (A := .arr A) (B := .arr A) (aopA7_7_TakeWhile.prefC.rel ≫ Rel.Lang.listRelator.map p) ≫ Rel.Lang.elemsDen°) ≫
            (Rel.Lang.elemsDen ≫ prelude.est.rel Q)) ≤ 𝟙 _ := by
      rintro ws zs ⟨u, ⟨s, hs, _, rfl, hw⟩, ⟨s', hs', _, rfl, hz⟩⟩
      have hm := (Rel.Lang.lamSet_iff _ _ _).1 hs
      have hm' := (Rel.Lang.lamSet_iff _ _ _).1 hs'
      obtain ⟨hw1, hw2⟩ := (prelude.est_rel_iff Q s.1 ws).1 hw
      obtain ⟨hz1, hz2⟩ := (prelude.est_rel_iff Q s'.1 zs).1 hz
      have hz1' : zs ∈ s.1 := (hm zs).2 ((hm' zs).1 hz1)
      have hw1' : ws ∈ s'.1 := (hm' ws).2 ((hm ws).1 hw1)
      exact h ws zs ⟨⟨u, (hm ws).1 hw1, (hm zs).1 hz1'⟩, hw2 zs hz1', hz2 ws hw1'⟩
    -- not ported: discNil_apply (454): host-level pointwise fact about `⊸ nil` on a pair, no relation statement
    -- not ported: takewhile_cata_le (655): needs `R = length ≤ length°` on `[α]` (no universe at `[α]`)
    -- not ported: takewhile_entire (675): needs `dom` of the takewhile catamorphism over host list types
    -- not ported: takewhile_eq_cata (422): host `List.takeWhile` function equality, no relation form
    -- not ported: takewhile_step (616): needs `R = length ≤ length°` and host list recursion

end Rel.Programs
