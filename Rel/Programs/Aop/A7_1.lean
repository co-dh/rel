import Rel.Programs.Prelude
import Rel.Programs.Prelude.SourceLean
import Rel.Lang.Laws.AopA7_1

/-! # Laws of AOP `A7_1.lean` (companion `07-optimisation.typ`), in Rel

Each theorem is named after its freyd declaration's last component, with the declaration and the companion position
(chapter file : line) beside it. `τ` is freyd's `singletonMap`; `Λ(S)` has a sorted list at every point where the
premise `dom(Λ(S)) = 𝟙` holds. -/

namespace Rel.Programs

open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA7_1 where
    theorem singletonMapCompLb(R : A ⟶ A) : τ (∋°\R) = R by Rel.Lang.Tm.singletonMapCompLb_den  -- Freyd.Alg.singletonMap_comp_lb, 07-optimisation.typ:61
    theorem lamCompLb(S : B ⟶ A, R : A ⟶ C) if dom(Λ(S)) = 𝟙 then Λ(S) (∋°\R) = S°\R by Rel.Lang.Tm.lamCompLb_den  -- Freyd.Alg.Λ_comp_lb, 07-optimisation.typ:81
    -- `\` at the whole types is `Core.Rel.ldiv`; `Λ` into sets is `lamDen ≫ elemsDen°`, `∋` on sets `elemsDen ≫ memDen`
    lean theorem lamCompLb' {A B C : Obj} (S : _root_.Rel B.El A.El) (R : _root_.Rel A.El C.El)
        (h : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 B.El) :
        (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫ Core.Rel.ldiv (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)° R =
          Core.Rel.ldiv S° R :=
      Core.Rel.ext fun b c => by
        constructor
        · rintro ⟨s, hs, hr⟩ x hx
          exact hr x ((Rel.Lang.elemsDen_memDen s x).2 (((Rel.Lang.lamSet_iff S b s).1 hs x).2 hx))
        · intro hr
          obtain ⟨⟨_, s⟩, ⟨_, hs⟩, _⟩ : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) b b := by rw [h]
          exact ⟨s, hs, fun x hx => hr x (((Rel.Lang.lamSet_iff S b s).1 hs x).1 ((Rel.Lang.elemsDen_memDen s x).1 hx))⟩
    -- the instance `S = 𝟙` of `lamCompLb'`, as `τ` is `Λ(𝟙)`
    lean theorem singletonMapCompLb' {A C : Obj} (R : _root_.Rel A.El C.El) :
        (τ : _root_.Rel A.El (Obj.set A).El) ≫ Core.Rel.ldiv (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)° R = R :=
      (lamCompLb' (𝟙 A.El) R ((_root_.Rel.Lang.dom_pair _).trans preludeLean.lamIdDom)).trans
        (Core.Rel.ext fun a c => ⟨fun hr => hr a rfl, fun hr x e => e ▸ hr⟩)
    theorem memLeftDivEq(Z : A ⟶ C) if dom(Λ(Z°)) = 𝟙 then ∋°\Z = (∋°\∋°) (Λ(Z°))° by Rel.Lang.Tm.memLeftDivEq_den  -- Freyd.Alg.mem_leftDiv_eq, 00-laws.typ:453

    lean theorem memLeftDivEq' {A C : Obj} (Z : _root_.Rel A.El C.El)
        (h : dom (Rel.Lang.lamDen Z° ≫ Rel.Lang.elemsDen°) = 𝟙 C.El) :
        Core.Rel.ldiv (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)° Z =
          Core.Rel.ldiv (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)° (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)° ≫
            (Rel.Lang.lamDen Z° ≫ Rel.Lang.elemsDen°)° :=
      Core.Rel.ext fun s c => by
        constructor
        · intro hz
          obtain ⟨⟨_, t⟩, ⟨_, ht⟩, _⟩ : dom (Rel.Lang.lamDen Z° ≫ Rel.Lang.elemsDen°) c c := by rw [h]
          exact ⟨t, fun x hx => (Rel.Lang.elemsDen_memDen t x).2 (((Rel.Lang.lamSet_iff Z° c t).1 ht x).2 (hz x hx)), ht⟩
        · rintro ⟨t, hst, ht⟩ x hx
          exact ((Rel.Lang.lamSet_iff Z° c t).1 ht x).1 ((Rel.Lang.elemsDen_memDen t x).1 (hst x hx))
    theorem lamCompEst(S : B ⟶ A, Q : A ⟶ A) if dom(Λ(S)) = 𝟙 then Λ(S) elems est(Q) = S ∩ (S°\(Q° ∪ ran(S))) by Rel.Lang.Tm.lamCompEst_den  -- Freyd.Alg.Λ_comp_est, 07-optimisation.typ:29
    theorem lamCompEstContext(S : B ⟶ A, Q : A ⟶ A) if dom(Λ(S)) = 𝟙 then Λ(S) elems est((Q ∪ 𝟙) ∩ (S°S)) = Λ(S) elems est(Q) by Rel.Lang.Tm.lamCompEstContext_den  -- Freyd.Alg.Λ_comp_est_context, 07-optimisation.typ:30
    theorem singletonMapCompEst(Q : A ⟶ A) : τ elems est(Q) = 𝟙 ∩ (Q ∪ 𝟙)° by Rel.Lang.Tm.singletonMapCompEst_den  -- Freyd.Alg.singletonMap_comp_est, 07-optimisation.typ:27

    lean theorem lamCompEst' {A B : Obj} (S : _root_.Rel B.El A.El) (Q : _root_.Rel A.El A.El)
        (h : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) = 𝟙 B.El) :
        (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫ Rel.Lang.elemsDen ≫ est Q = S ⊓ Core.Rel.ldiv S° (Q° ⊔ ran S) :=
      Core.Rel.ext fun b a => by
        constructor
        · rintro ⟨s, hs, _, rfl, he⟩
          have hm := (Rel.Lang.lamSet_iff S b s).1 hs
          obtain ⟨ha, hall⟩ := (prelude.est_rel_iff Q s.1 a).1 he
          refine ⟨(hm a).1 ha, fun c hc => ?_⟩
          rcases hall c ((hm c).2 hc) with hq | rfl
          · exact Or.inl hq
          · exact Or.inr ⟨rfl, b, (hm _).1 ha, (hm _).1 ha⟩
        · rintro ⟨hba, hall⟩
          obtain ⟨⟨_, s⟩, ⟨_, hs⟩, _⟩ : dom (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) b b := by rw [h]
          have hm := (Rel.Lang.lamSet_iff S b s).1 hs
          refine ⟨s, hs, s.1, rfl, (prelude.est_rel_iff Q s.1 a).2 ⟨(hm a).2 hba, fun c hc => ?_⟩⟩
          rcases hall c ((hm c).1 hc) with hq | ⟨rfl, -⟩
          · exact Or.inl hq
          · exact Or.inr rfl
    -- stronger than `lamCompEstContext`: no premise, as `est` reads `Q` only between members of one image
    lean theorem lamCompEstContext' {A B : Obj} (S : _root_.Rel B.El A.El) (Q : _root_.Rel A.El A.El) :
        (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫ Rel.Lang.elemsDen ≫ est ((Q ⊔ 𝟙 A.El) ⊓ S° ≫ S) =
          (Rel.Lang.lamDen S ≫ Rel.Lang.elemsDen°) ≫ Rel.Lang.elemsDen ≫ est Q :=
      Core.Rel.ext fun b a => exists_congr fun s => and_congr_right fun hs => exists_congr fun ys =>
        and_congr_right fun e => by
          obtain rfl : ys = s.1 := e
          have hm := (Rel.Lang.lamSet_iff S b s).1 hs
          rw [prelude.est_rel_iff, prelude.est_rel_iff]
          refine and_congr_right fun ha => forall₂_congr fun c hc => ⟨?_, ?_⟩
          · rintro (⟨hq, -⟩ | e)
            · exact hq
            · exact Or.inr e
          · exact fun hq => Or.inl ⟨hq, b, (hm a).1 ha, (hm c).1 hc⟩
    -- the instance `S = 𝟙` of `lamCompEst'`, as `τ` is `Λ(𝟙)`
    lean theorem singletonMapCompEst' {A : Obj} (Q : _root_.Rel A.El A.El) :
        (τ : _root_.Rel A.El (Obj.set A).El) ≫ Rel.Lang.elemsDen ≫ est Q = 𝟙 A.El ⊓ (Q ⊔ 𝟙 A.El)° :=
      (lamCompEst' (𝟙 A.El) Q ((_root_.Rel.Lang.dom_pair _).trans preludeLean.lamIdDom)).trans (Core.Rel.ext fun a a' => and_congr_right fun e => by
        subst e
        exact ⟨fun h => (h a rfl).imp id fun h => h.1, fun h c hc => by
          subst hc; exact h.imp id fun _ => ⟨rfl, _, rfl, rfl⟩⟩)
    theorem powerRelMapCompEst(f : A ⟶ B, Q : B ⟶ B) if dom(f) = 𝟙, f°f ⊑ 𝟙, dom(E(f)) = 𝟙 then E(f) elems est(Q) = elems est(f (Q ∪ 𝟙) f°) f by Rel.Lang.Tm.powerRelMapCompEst_den  -- Freyd.Alg.powerRel_map_comp_est, 07-optimisation.typ:33 (`P(f) = E(f)` for a map `f`, `powerRel_map`)
    theorem bigUnionCompLb(R : A ⟶ A, X : [[A]] ⟶ A) if X = ∋ ∋, dom(Λ(X)) = 𝟙 then Λ(X) (∋°\R) = ∋°\(∋°\R) by Rel.Lang.Tm.bigUnionCompLb_den  -- Freyd.Alg.bigUnion_comp_lb, 07-optimisation.typ:81 (`union = Λ(X)` with `X = ∋ ∋`; a premise `∋ ∋` would be typed at its own object, so `X` carries the type)

    -- `E(f)` is `Λ(∋ f)` into sets, as in `prelude.Ecomp'`
    lean theorem powerRelMapCompEst' {A B : Obj} (f : _root_.Rel A.El B.El) (Q : _root_.Rel B.El B.El)
        (hd : dom f = 𝟙 A.El) (hs : f° ≫ f ≤ 𝟙 B.El)
        (h : dom (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ f) ≫ Rel.Lang.elemsDen°) = 𝟙 (Obj.set A).El) :
        (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ f) ≫ Rel.Lang.elemsDen°) ≫ Rel.Lang.elemsDen ≫ est Q =
          Rel.Lang.elemsDen ≫ est (f ≫ (Q ⊔ 𝟙 B.El) ≫ f°) ≫ f :=
      Core.Rel.ext fun s b => by
        constructor
        · rintro ⟨t, ht, _, rfl, he⟩
          have hm := (Rel.Lang.lamSet_iff _ s t).1 ht
          obtain ⟨hb, hall⟩ := (prelude.est_rel_iff Q t.1 b).1 he
          obtain ⟨a, has, hab⟩ := (hm b).1 hb
          refine ⟨s.1, rfl, a, (prelude.est_rel_iff _ s.1 a).2 ⟨(Rel.Lang.elemsDen_memDen s a).1 has, fun a' ha' => ?_⟩, hab⟩
          obtain ⟨⟨_, b'⟩, ⟨_, hb'⟩, _⟩ : dom f a' a' := by rw [hd]
          exact Or.inl ⟨b, hab, b', hall b' ((hm b').2 ⟨a', (Rel.Lang.elemsDen_memDen s a').2 ha', hb'⟩), hb'⟩
        · rintro ⟨_, rfl, a, he, hab⟩
          obtain ⟨ha, hall⟩ := (prelude.est_rel_iff _ s.1 a).1 he
          obtain ⟨⟨_, t⟩, ⟨_, ht⟩, _⟩ :
              dom (Rel.Lang.lamDen ((Rel.Lang.elemsDen ≫ Rel.Lang.memDen) ≫ f) ≫ Rel.Lang.elemsDen°) s s := by rw [h]
          have hm := (Rel.Lang.lamSet_iff _ s t).1 ht
          refine ⟨t, ht, t.1, rfl, (prelude.est_rel_iff Q t.1 b).2
            ⟨(hm b).2 ⟨a, (Rel.Lang.elemsDen_memDen s a).2 ha, hab⟩, fun c hc => ?_⟩⟩
          obtain ⟨a', ha', hac⟩ := (hm c).1 hc
          rcases hall a' ((Rel.Lang.elemsDen_memDen s a').1 ha') with ⟨b1, hab1, c1, hq, hac1⟩ | rfl
          · obtain rfl := hs _ _ ⟨a, hab1, hab⟩
            obtain rfl := hs _ _ ⟨a', hac1, hac⟩
            exact hq
          · exact Or.inr (hs _ _ ⟨a, hab, hac⟩)
    -- the instance `S = ∋ ∋` of `lamCompLb'` (`X` inlined): `∋°\` of a composite is the nested `∋°\(∋°\ …)`
    lean theorem bigUnionCompLb' {A : Obj} (R : _root_.Rel A.El A.El)
        (h : dom (Rel.Lang.lamDen (Rel.Lang.memDen (A := .arr A) ≫ Rel.Lang.memDen (A := A)) ≫ Rel.Lang.elemsDen°) =
          𝟙 (Obj.arr (.arr A)).El) :
        (Rel.Lang.lamDen (Rel.Lang.memDen (A := .arr A) ≫ Rel.Lang.memDen (A := A)) ≫ Rel.Lang.elemsDen°) ≫
            Core.Rel.ldiv (Rel.Lang.elemsDen ≫ Rel.Lang.memDen)° R =
          Core.Rel.ldiv (Rel.Lang.memDen (A := .arr A))° (Core.Rel.ldiv (Rel.Lang.memDen (A := A))° R) :=
      (lamCompLb' _ R h).trans (Core.Rel.ext fun _ _ =>
        ⟨fun hr ys hys x hx => hr x ⟨ys, hys, hx⟩, fun hr x ⟨ys, hys, hx⟩ => hr ys hys x hx⟩)

-- not ported: powerRel_comp_est_le (Freyd.Alg.powerRel_comp_est_le, 07-optimisation.typ:196), powerRel_est_eq_bigUnion (07-optimisation.typ:39, 10-appendix.typ:85), powerRel_est_le_bigUnion (07-optimisation.typ:212): `powerRel` has no closed Rel term (A5_4: `∋°` under `\` needs keys where none are supplied), and the last two also need `union`, which has no prelude row

end Rel.Programs
