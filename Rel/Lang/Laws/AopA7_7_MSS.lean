import Rel.Lang.Laws.Map
import Rel.Lang.Laws.MssFuse
import Rel.Lang.Laws.AopA10_4_Tex
import Rel.Lang.Laws.EstMap
import Rel.Lang.Laws.AopA5_3

/-! # Laws of freyd `AOP/A7_7_MSS.lean` (Ex 7.40, the maximum segment sum), on the concrete core

`Rel.Lang.Tm.<name>_den` is the law of the row `<name>` read off `Tm.den`; `Rel/Programs/Aop/A7_7_MSS.lean` states it. The
rows are stated at an arbitrary seed `e`, step `P` and order `R` (the stronger form: `zero`, `plus`, `≥` are instances). -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `mss_mono` at any seed `e`, step `P`, order `R`: `F(R)[e, ⊤e ∪ P] ≤ [e, ⊤e ∪ P] R` when `e ≤ e R` (the `zero` arm; `R`
    reflexive on `e`'s values) and `⟨π₁,π₂R⟩P ≤ P R` (`plus` monotone). The `⊤e` arm discards its argument, so it is the
    seed arm again (`Tm.topSeed_den`). -/
theorem Tm.mssMono_den {D B : Obj} {e : Tm .one B} {P : Tm (.prod D B) B} {R : Tm B B} (ρ : Val)
    (he : e.den ρ ≤ (Tm.comp e R).den ρ)
    (hP : (Tm.comp (Tm.pair Tm.outl (Tm.comp Tm.outr R)) P).den ρ ≤ (Tm.comp P R).den ρ) :
    (Tm.join (Tm.comp Tm.inl.conv e) (Tm.comp Tm.inr.conv (Tm.comp (Tm.pair Tm.outl (Tm.comp Tm.outr R))
        (Tm.join (Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) e) P)))).den ρ ≤
      (Tm.comp (Tm.join (Tm.comp Tm.inl.conv e) (Tm.comp Tm.inr.conv
        (Tm.join (Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) e) P))) R).den ρ := by
  refine Tm.tex_fusion_condition_den ρ he ?_
  refine fun m b h => ?_
  obtain ⟨q, hq, hs⟩ := h
  rcases m with ⟨x, w⟩
  have hT := Tm.topSeed_rel (A := D.prod B) ρ e
  simp only [Tm.den] at hT hq hs ⊢
  rw [hT] at hs ⊢
  obtain ⟨q1, q2⟩ := q
  simp only [Core.Rel.rpair, Core.Rel.graph] at hq
  obtain ⟨rfl, y, rfl, hR⟩ := hq
  rcases hs with ⟨t, ht⟩ | hs
  · obtain ⟨c, hc, hRc⟩ := he t b ht
    exact ⟨c, Or.inl ⟨t, hc⟩, hRc⟩
  · obtain ⟨c, hc, hRc⟩ := hP (q1, y) b ⟨(q1, q2), by simpa [Tm.den, Core.Rel.rpair, Core.Rel.graph] using hR, hs⟩
    exact ⟨c, Or.inr hc, hRc⟩

/-- `mss_step` at any seed `e` (simple), step `S`, order `R`: `Λ([e,S]) est(R) = [e, Λ(S) est(R)]`. The `inl` arm is
    `estMap` (the extreme of the singleton `Λ(e)`), the `inr` arm is `Λ(S)` itself. -/
theorem mssStep_core {D B : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (D.prod B).El B.El)
    (TQ : _root_.Rel (B.prod B).El (B.prod B).El) (hs : e° ∘r e ≤ 𝟙 _) :
    lamDen (A := .sum .one (D.prod B)) (Core.Rel.junc e S) ∘r estDen TQ =
      Core.Rel.junc e (lamDen S ∘r estDen TQ) := by
  rw [lamDen_junc, Core.Rel.junc_comp, ← lamDen_id_EDen e, Relation.comp_assoc, estMap_den e TQ hs]

theorem Tm.mssStep_den {D B : Obj} {e : Tm .one B} {S : Tm (.prod D B) B} {R : Tm B B} (ρ : Val)
    (hs : (Tm.comp e.conv e).den ρ ≤ (Tm.id (A := B)).den ρ) :
    (Tm.comp (Tm.lam (Tm.join (Tm.comp Tm.inl.conv e) (Tm.comp Tm.inr.conv S)))
      (.est (.dom (.meet .outr (.comp .outl R))))).den ρ =
    (Tm.join (Tm.comp Tm.inl.conv e) (Tm.comp Tm.inr.conv (Tm.comp (Tm.lam S)
      (.est (.dom (.meet .outr (.comp .outl R))))))).den ρ := by
  have h := mssStep_core (D := D) (e.den ρ) (S.den ρ) ((.dom (.meet .outr (.comp .outl R)) : Tm (.prod B B) (.prod B B)).den ρ) hs
  rw [← Tm.est_den ρ (.dom (.meet .outr (.comp .outl R)))] at h
  exact h

/-- `[N, ⊤N ∪ C] X = [e, ⟨π₁,π₂X⟩(⊤e ∪ P)]` from `N X = e`, `C X = ⟨π₁,π₂X⟩P` and `X` entire: the `⊤` arm passes
    through `⟨π₁,π₂X⟩` because `X` entire makes that pair entire. -/
theorem prefAlgCompSum_core {ι β γ ν : Type} (N : _root_.Rel ι γ) (C : _root_.Rel (β × γ) γ) (X : _root_.Rel γ ν)
    (e : _root_.Rel ι ν) (P : _root_.Rel (β × ν) ν) (hN : N ∘r X = e)
    (hC : C ∘r X = Core.Rel.rpair (graph Prod.fst) (graph Prod.snd ∘r X) ∘r P) (hX : 𝟙 _ ≤ X ∘r X°) :
    Core.Rel.junc N ((⊤ : _root_.Rel (β × γ) ι) ∘r N ⊔ C) ∘r X =
      Core.Rel.junc e (Core.Rel.rpair (graph Prod.fst) (graph Prod.snd ∘r X) ∘r ((⊤ : _root_.Rel (β × ν) ι) ∘r e ⊔ P)) := by
  rw [Core.Rel.junc_comp, Core.Rel.union_comp, Relation.comp_assoc, hN, hC]
  congr 1
  refine Core.Rel.ext fun ⟨a, l⟩ v => ⟨?_, ?_⟩
  · rintro (⟨i, -, hi⟩ | ⟨q, hq, hP⟩)
    · obtain ⟨y, hy, -⟩ := hX l l rfl
      exact ⟨(a, y), ⟨rfl, l, rfl, hy⟩, .inl ⟨i, trivial, hi⟩⟩
    · exact ⟨q, hq, .inr hP⟩
  · rintro ⟨q, hq, ⟨i, -, hi⟩ | hP⟩
    · exact .inl ⟨i, trivial, hi⟩
    · exact .inr ⟨q, hq, hP⟩

/-- `prefAlg_comp_sum` for any `X` entire with `nil X = e` and `cons X = ⟨π₁,π₂X⟩P` (`sum`'s equations): the algebra
    `[nil, ⊤nil ∪ cons]` of `prefix` composed with `X` is `F(X)[e, ⊤e ∪ P]`. The `⊤` arm is the seed arm because `X` is entire. -/
theorem Tm.prefAlgCompSum_den {B L V : Obj} {N : Tm .one L} {C : Tm (.prod B L) L} {X : Tm L V} {e : Tm .one V}
    {P : Tm (.prod B V) V} (ρ : Val)
    (hN : (Tm.comp (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst) (Tm.comp N X)).den ρ = e.den ρ)
    (hC : (Tm.comp C X).den ρ = (Tm.comp (Tm.pair Tm.outl (Tm.comp Tm.outr X)) P).den ρ)
    (hX : (Tm.dom X).den ρ = (Tm.id (A := L)).den ρ) :
    (Tm.comp (Tm.join (Tm.comp Tm.inl.conv N) (Tm.comp Tm.inr.conv
        (Tm.join (Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) N) C))) X).den ρ =
      (Tm.join (Tm.comp Tm.inl.conv e) (Tm.comp Tm.inr.conv (Tm.comp (Tm.pair Tm.outl (Tm.comp Tm.outr X))
        (Tm.join (Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) e) P)))).den ρ := by
  have hU : ∀ a b : Obj.one.El, (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst : Tm .one .one).den ρ a b := fun a b => by
    simp only [Tm.den]
    exact ⟨⟨0, by simp⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hNX : ∀ v, (∃ l, N.den ρ () l ∧ X.den ρ l v) ↔ e.den ρ () v := fun v => by
    have := congrFun (congrFun hN ()) v
    simp only [Tm.den, Relation.Comp] at this
    rw [← this]
    exact ⟨fun ⟨l, h1, h2⟩ => ⟨(), hU _ _, l, h1, h2⟩, fun ⟨_, _, l, h1, h2⟩ => ⟨l, h1, h2⟩⟩
  have hXe : ∀ l, ∃ y, X.den ρ l y := fun l => by
    have h : (Tm.dom X).den ρ l l := by rw [hX]; rfl
    rw [Tm.dom_den] at h
    obtain ⟨-, y, hy, -⟩ := h
    exact ⟨y, hy⟩
  have hT : ∀ {A' : Obj} (s : Tm .one A'), (Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) s :
      Tm (.prod B A') A').den ρ = (⊤ : _root_.Rel (B.prod A').El Unit) ∘r s.den ρ := fun s =>
    (Tm.topSeed_rel ρ s).trans (Core.Rel.ext fun _ _ => ⟨fun ⟨t, h⟩ => ⟨t, trivial, h⟩, fun ⟨t, _, h⟩ => ⟨t, h⟩⟩)
  change Core.Rel.junc (N.den ρ) ((Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) N : Tm (.prod B L) L).den ρ
      ⊔ C.den ρ) ∘r X.den ρ = Core.Rel.junc (e.den ρ) (Core.Rel.rpair (graph Prod.fst) (graph Prod.snd ∘r X.den ρ) ∘r
      ((Tm.comp (.top (Tm.uni (Gen.oneV false (USize.ofNat 1)).fst)) e : Tm (.prod B V) V).den ρ ⊔ P.den ρ))
  rw [hT N, hT e]
  exact prefAlgCompSum_core _ _ _ _ _ (Core.Rel.ext fun ⟨⟩ v => hNX v) hC
    fun l _ h => by subst h; exact (hXe l).elim fun y hy => ⟨y, hy, hy⟩

/-- `cons_comp_sum` at the right fold `X = ⦇[e,P]⦈ʳ` (any seed `E`, step `P`): `cons X = ⟨π₁,π₂X⟩P`, the fold's equation on a
    `cons`. For the prelude's left-fold `sum` the two sides differ on overflow of the bounded sums. -/
theorem Tm.consCompSum_den {B V : Obj} {E : Tm V V} {P : Tm (.prod B V) V} (ρ : Val) :
    (Tm.comp (Tm.prim (rowOf "cons")) (Tm.foldr E P) : Tm (.prod B (.arr B)) V).den ρ =
      (Tm.comp (Tm.pair Tm.outl (Tm.comp Tm.outr (Tm.foldr E P))) P).den ρ := by
  refine Core.Rel.ext fun ⟨a, xs⟩ w => ?_
  simp only [Tm.den, Prim.den_cons, Core.Rel.rpair, Core.Rel.graph]
  constructor
  · rintro ⟨l, rfl, h⟩
    obtain ⟨u, hu, hs⟩ := (foldrDen_cons _ _ a xs w).1 h
    exact ⟨(a, u), ⟨rfl, xs, rfl, hu⟩, hs⟩
  · rintro ⟨⟨a', u⟩, ⟨rfl, xs', rfl, hu⟩, hs⟩
    exact ⟨a' :: xs', rfl, (foldrDen_cons _ _ a' xs' w).2 ⟨u, hu, hs⟩⟩

end Rel.Lang
