module

public import Rel.Lang.PreludeDfn
public import Rel.Lang.Laws.Map
public import Rel.Lang.PreludeRows
public import Rel.Lang.Laws.Power

@[expose] public section

/-! # Laws of AOP `A7_1` on the concrete core, read off `Tm.den`

`∋°\R` is `Tm.ldiv (id ≫ mem)° R id id`: at a type variable the universes are `𝟙`, so the division's guard is
vacuous. Each lemma is `Rel/Programs/Aop/A7_1.lean`'s theorem of that name. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `∋` on `P(A)` after `𝟙`, as `∋°\R` elaborates it: a set to its members (`Tm.setMem_iff`). -/
theorem Tm.setMemId_iff {A : Obj} (ρ : Val) (s : (Obj.set A).El) (a : A.El) :
    (Tm.comp Tm.id (Tm.setMem A)).den ρ s a ↔ a ∈ s.1 := by
  rw [Tm.den_comp_eq]
  exact ⟨fun ⟨_, e, h⟩ => by cases e; exact (Tm.setMem_iff ρ _ _).1 h, fun h => ⟨s, rfl, (Tm.setMem_iff ρ _ _).2 h⟩⟩

/-- `τ (∋°\R) = R`: the singleton `{a}` has the one element `a`. -/
theorem Tm.singletonMapCompLb_den {A : Obj} {R : Tm A A} (ρ : Val) :
    (Tm.comp (Tm.comp (Tm.prim (rowOf "τ") : Tm A (.arr A)) (Tm.prim setifyRow))
      (Tm.ldiv (Tm.comp Tm.id (Tm.setMem A)).conv R Tm.id Tm.id)).den ρ = R.den ρ := by
  refine Core.Rel.ext fun a c => ?_
  have ht : ∀ s : (Obj.set A).El,
      (Tm.comp (Tm.prim (rowOf "τ") : Tm A (.arr A)) (Tm.prim setifyRow)).den ρ a s ↔ Obj.elems s = [a] := fun s =>
    (Tm.toSet_iff_of_asc ρ (Tm.prim (rowOf "τ")) (fun a l h => by simp only [Tm.den, Prim.den_tau] at h; exact h ▸ List.pairwise_singleton _ _) a s).trans (by simp only [Tm.den, Prim.den_tau])
  rw [Tm.den_comp_eq]
  refine ⟨fun ⟨s, hs, hd⟩ => ?_, fun h => ?_⟩
  · exact (ldivDen_iff.1 hd).1 a ((Tm.setMemId_iff ρ s a).2 ((Obj.mem_elems _ _).1 (by rw [(ht s).1 hs]; exact List.mem_singleton_self a)))
  · refine ⟨A.setOf [a] (List.pairwise_singleton _ _), (ht _).2 (Obj.elems_setOf _ _ _),
      ldivDen_iff.2 ⟨fun a' ha' => ?_, .inl ⟨a, (Tm.setMemId_iff ρ _ a).2 ((Obj.mem_elems _ _).1 (by rw [Obj.elems_setOf _ _ (List.pairwise_singleton _ _)]; exact List.mem_singleton_self a))⟩⟩⟩
    have hm := (Obj.mem_elems _ _).2 ((Tm.setMemId_iff ρ _ a').1 ha')
    rw [Obj.elems_setOf] at hm
    obtain rfl := List.mem_singleton.1 hm
    exact h

/-- `Λ(S) (∋°\R) = S°\R`, where `Λ(S)` has a set at every point. -/
theorem Tm.lamCompLb_den {A B C : Obj} {S : Tm B A} {R : Tm A C} (ρ : Val)
    (h : (Tm.dom S.setLam).den ρ = (Tm.id (A := B)).den ρ) :
    (Tm.comp S.setLam (Tm.ldiv (Tm.comp Tm.id (Tm.setMem A)).conv R Tm.id Tm.id)).den ρ =
      (Tm.ldiv S.conv R Tm.id Tm.id).den ρ := by
  have e := Tm.entire_of_dom h
  refine Core.Rel.ext fun b c => ?_
  rw [Tm.den_comp_eq]
  refine ⟨fun ⟨s, hl, hd⟩ => ?_, fun hd => ?_⟩
  · have hm := (Tm.setLam_iff ρ S b s).1 hl
    exact ldivDen_iff.2 ⟨fun a ha => (ldivDen_iff.1 hd).1 a ((Tm.setMemId_iff ρ s a).2 ((hm a).2 ha)),
      .inr ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩⟩
  · obtain ⟨s, hl⟩ := e b
    have hm := (Tm.setLam_iff ρ S b s).1 hl
    exact ⟨s, hl, ldivDen_iff.2 ⟨fun a ha => (ldivDen_iff.1 hd).1 a ((hm a).1 ((Tm.setMemId_iff ρ s a).1 ha)),
      .inr ⟨⟨s, rfl⟩, ⟨c, rfl⟩⟩⟩⟩

/-- `union = Λ(X)` for `X = ∋ ∋`, so `union (∋°\R) = ∋°\(∋°\R)`: `Λ_comp_lb` at `S = X`, with `(∋ ∋)°\R = ∋°\(∋°\R)`. -/
theorem Tm.bigUnionCompLb_den {A C : Obj} {R : Tm A C} {X : Tm (.arr (.arr A)) A} (ρ : Val)
    (hX : X.den ρ = (Tm.comp (Tm.mem (B := .arr A)) Tm.mem).den ρ)
    (h : (Tm.dom X.setLam).den ρ = (Tm.id (A := .arr (.arr A))).den ρ) :
    (Tm.comp X.setLam (Tm.ldiv (Tm.comp Tm.id (Tm.setMem A)).conv R Tm.id Tm.id)).den ρ =
      (Tm.ldiv (Tm.comp Tm.id Tm.mem).conv (Tm.ldiv (Tm.comp Tm.id Tm.mem).conv R Tm.id Tm.id) Tm.id Tm.id).den ρ := by
  rw [Tm.lamCompLb_den ρ h]
  refine Core.Rel.ext fun xss c => ?_
  simp only [Tm.den, hX]
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · refine ldivDen_iff.2 ⟨?_, .inr ⟨⟨xss, rfl⟩, ⟨c, rfl⟩⟩⟩
    rintro xs ⟨y, rfl, hxs⟩
    refine ldivDen_iff.2 ⟨?_, .inr ⟨⟨xs, rfl⟩, ⟨c, rfl⟩⟩⟩
    rintro a ⟨z, rfl, ha⟩
    exact (ldivDen_iff.1 hd).1 a ⟨xs, hxs, ha⟩
  · refine ldivDen_iff.2 ⟨?_, .inr ⟨⟨xss, rfl⟩, ⟨c, rfl⟩⟩⟩
    rintro a ⟨xs, hxs, ha⟩
    exact (ldivDen_iff.1 ((ldivDen_iff.1 hd).1 xs ⟨xss, rfl, hxs⟩)).1 a ⟨xs, rfl, ha⟩

/-- `∋°\Z = (∋°\∋°) Λ(Z°)°`: `xs` lies in `Z`'s column at `c` iff it is inside the set of `c`'s `Z`-preimages.
    The elaborator types the bare `∋` of `∋°\Z` at `[A]` (its source has no constraint), the one inside `Λ`'s at `P(A)`. -/
theorem Tm.memLeftDivEq_den {A C : Obj} {Z : Tm A C} (ρ : Val)
    (h : (Tm.dom Z.conv.setLam).den ρ = (Tm.id (A := C)).den ρ) :
    (Tm.ldiv (Tm.comp Tm.id Tm.mem).conv Z Tm.id Tm.id).den ρ =
      (Tm.comp (Tm.ldiv (Tm.comp Tm.id Tm.mem).conv (Tm.comp Tm.id (Tm.setMem A)).conv Tm.id Tm.id)
        (Tm.comp Tm.id Z.conv.setLam).conv).den ρ := by
  have e := Tm.entire_of_dom h
  refine Core.Rel.ext fun xs c => ?_
  rw [Tm.den_comp_eq]
  refine ⟨fun hd => ?_, fun ⟨ys, hs, b, hb, hl⟩ => ?_⟩
  · obtain ⟨ys, hl⟩ := e c
    have hm := (Tm.setLam_iff ρ _ c ys).1 hl
    exact ⟨ys, ldivDen_iff.2 ⟨fun a ha => (Tm.setMemId_iff ρ ys a).2 ((hm a).2 ((ldivDen_iff.1 hd).1 a ha)),
      .inr ⟨⟨xs, rfl⟩, ⟨ys, rfl⟩⟩⟩, c, (rfl : c = c), hl⟩
  · obtain rfl : c = b := hb
    have hm := (Tm.setLam_iff ρ _ c ys).1 hl
    exact ldivDen_iff.2 ⟨fun a ha => (hm a).1 ((Tm.setMemId_iff ρ ys a).1 ((ldivDen_iff.1 hs).1 a ha)),
      .inr ⟨⟨xs, rfl⟩, ⟨c, rfl⟩⟩⟩

/-- The prelude's `est(Q)` is freyd's `est(Q ∪ 𝟙) = ∋ ∩ (∈ \ (Q ∪ 𝟙)°)`: the extreme under `Q ∪ 𝟙`, no reflexivity needed. -/
theorem Tm.estPairTest_den {B : Obj} (Q : Tm B B) (ρ : Val) :
    (Tm.est (pairTest Q)).den ρ =
      (memDen : _root_.Rel (Obj.El (.arr B)) (Obj.El B)) ⊓ memDen° \ (Q.den ρ ⊔ 𝟙 _)° := by
  refine Core.Rel.ext fun xs c => ?_
  rw [Tm.est_den]
  refine (estDen_iff _ xs c).trans ?_
  simp only [Tm.pairTest_den, Core.Rel.ldiv_apply, flip, Function.flip_def]
  refine and_congr_right fun _ => ?_
  refine ⟨fun h a ha => ?_, fun h ⟨a, ha, hne, hq⟩ => ?_⟩
  · by_cases hq : Q.den ρ c a
    · exact .inl hq
    · by_cases he : c = a
      · exact .inr he
      · exact absurd ⟨a, ha, fun e => he e.symm, hq⟩ h
  · rcases h a ha with h | h
    · exact hq h
    · exact hne h.symm

/-- `Λ(S) est(Q) = S ∩ (S°\(Q ∪ 𝟙)°)` (freyd `Λ_comp_est`); `𝟙` under `\` is `ran(S)`, which agrees with it on
    every pair the division reads (`a' ∈ S b`), because a closed `𝟙` is no operand of `\`. -/
theorem Tm.lamCompEst_den {A B : Obj} {S : Tm B A} {Q : Tm A A} (ρ : Val)
    (h : (Tm.dom S.setLam).den ρ = (Tm.id (A := B)).den ρ) :
    (Tm.comp (Tm.lam S) (Tm.est (pairTest Q))).den ρ =
      (Tm.meet S (Tm.ldiv S.conv (Tm.join Q.conv (Tm.ran S)) Tm.id Tm.id)).den ρ := by
  have e := Tm.entire_of_dom h
  refine Core.Rel.ext fun b c => ?_
  change (Relation.Comp (Tm.den ρ (Tm.lam S)) (Tm.den ρ (Tm.est (pairTest Q)))) b c ↔ _
  rw [Tm.estPairTest_den]
  simp only [Tm.den, Tm.ran_den]
  refine ⟨fun ⟨ys, hl, hm, hn⟩ => ?_, fun ⟨hs, hd⟩ => ?_⟩
  · obtain ⟨-, hy⟩ := (lamDen_iff _ _ _).1 hl
    refine ⟨(hy c).1 hm, ldivDen_iff.2 ⟨fun a ha => ?_, .inr ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩⟩⟩
    rcases hn a ((hy a).2 ha) with hq | heq
    · exact .inl hq
    · subst heq
      exact .inr ⟨rfl, b, ha, ha⟩
  · obtain ⟨t, ht⟩ := e b
    have hl := (Tm.toSet_iff ρ _ b t).1 ht
    obtain ⟨-, hy⟩ := (lamDen_iff _ _ _).1 hl
    refine ⟨Obj.elems t, hl, (hy c).2 hs, fun a ha => ?_⟩
    rcases (ldivDen_iff.1 hd).1 a ((hy a).1 ha) with hq | ⟨heq, -⟩
    · exact .inl hq
    · exact .inr heq.symm

/-- freyd `Λ_comp_est_context`: `Λ(S) est(R ∩ S°S) = Λ(S) est(R)` at `R ≜ Q ∪ 𝟙`; no totality of `Λ(S)` is used. -/
theorem Tm.lamCompEstContext_den {A B : Obj} {S : Tm B A} {Q : Tm A A} (ρ : Val)
    (_ : (Tm.dom S.setLam).den ρ = (Tm.id (A := B)).den ρ) :
    (Tm.comp (Tm.lam S) (Tm.est (pairTest (Tm.meet (Tm.join Q Tm.id) (Tm.comp S.conv S))))).den ρ =
      (Tm.comp (Tm.lam S) (Tm.est (pairTest Q))).den ρ := by
  refine Core.Rel.ext fun b c => ?_
  change (Relation.Comp (Tm.den ρ (Tm.lam S)) (Tm.den ρ (Tm.est (pairTest _)))) b c ↔
    (Relation.Comp (Tm.den ρ (Tm.lam S)) (Tm.den ρ (Tm.est (pairTest Q)))) b c
  rw [Tm.estPairTest_den, Tm.estPairTest_den]
  simp only [Tm.den]
  refine ⟨fun ⟨ys, hl, hm, hn⟩ => ?_, fun ⟨ys, hl, hm, hn⟩ => ?_⟩
  · refine ⟨ys, hl, hm, fun a ha => ?_⟩
    rcases hn a ha with ⟨hq, -⟩ | heq
    · exact hq
    · exact .inr heq
  · obtain ⟨-, hy⟩ := (lamDen_iff _ _ _).1 hl
    refine ⟨ys, hl, hm, fun a ha => ?_⟩
    rcases hn a ha with hq | heq
    · by_cases hca : c = a
      · exact .inr hca
      · exact .inl ⟨.inl hq, b, (hy c).1 hm, (hy a).1 ha⟩
    · exact .inr heq

/-- freyd `singletonMap_comp_est`: `τ est(Q) = 𝟙 ∩ (Q ∪ 𝟙)°`. -/
theorem Tm.singletonMapCompEst_den {A : Obj} {Q : Tm A A} (ρ : Val) :
    (Tm.comp (Tm.prim (rowOf "τ")) (Tm.est (pairTest Q))).den ρ =
      (Tm.meet Tm.id (Tm.join Q.conv Tm.id)).den ρ := by
  refine Core.Rel.ext fun a c => ?_
  change (Relation.Comp (Tm.den ρ (Tm.prim (rowOf "τ"))) (Tm.den ρ (Tm.est (pairTest Q)))) a c ↔ _
  rw [Tm.estPairTest_den]
  simp only [Tm.den, Prim.den_tau, Pi.inf_apply, inf_Prop_eq, Relation.Comp, exists_eq_left]
  refine ⟨fun ⟨hm, hn⟩ => ?_, fun h => ?_⟩
  · obtain rfl := List.mem_singleton.1 hm
    exact ⟨rfl, .inr rfl⟩
  · obtain ⟨hac, -⟩ := h
    subst hac
    exact ⟨List.mem_singleton_self _, fun x hx => .inr (List.mem_singleton.1 hx).symm⟩

/-- freyd `powerRel_map_comp_est` at `P(f) = E(f)` (`powerRel_map`): `E(f) est(Q) = est(f (Q ∪ 𝟙) f°) f`, `est` reading
    a set through `elems`; on the left `E(f) ≫ elems` is `Λ(∋ f)`'s ascending list. -/
theorem Tm.powerRelMapCompEst_den {A B : Obj} {f : Tm A B} {Q : Tm B B} (ρ : Val)
    (h1 : (Tm.dom f).den ρ = (Tm.id (A := A)).den ρ)
    (h2 : (Tm.comp f.conv f).den ρ ≤ (Tm.id (A := B)).den ρ)
    (h3 : (Tm.dom (Tm.comp (Tm.setMem A) f).setLam).den ρ = (Tm.id (A := .set A)).den ρ) :
    (Tm.comp (Tm.lam (Tm.comp (Tm.setMem A) f)) (Tm.est (pairTest Q))).den ρ =
      (Tm.comp (Tm.comp (Tm.prim elemsRow) (Tm.est (pairTest (Tm.comp (Tm.comp f (Tm.join Q Tm.id)) f.conv)))) f).den
        ρ := by
  have e1 := Tm.entire_of_dom h1
  have e3 := Tm.entire_of_dom h3
  have hs : ∀ a b b', f.den ρ a b → f.den ρ a b' → b = b' := fun a b b' h h' =>
    h2 b b' ⟨a, h, h'⟩
  refine Core.Rel.ext fun xs d => ?_
  obtain ⟨t, ht⟩ := e3 xs
  have hy := (Tm.toSet_iff ρ _ xs t).1 ht
  change (Relation.Comp (Tm.den ρ (Tm.lam (Tm.comp (Tm.setMem A) f))) (Tm.den ρ (Tm.est (pairTest Q)))) xs d ↔
    (Relation.Comp (Relation.Comp (Tm.den ρ (Tm.prim elemsRow : Tm (.set A) (.arr A)))
      (Tm.den ρ (Tm.est (pairTest (Tm.comp (Tm.comp f (Tm.join Q Tm.id)) f.conv))))) (Tm.den ρ f)) xs d
  rw [Tm.estPairTest_den, Tm.estPairTest_den]
  simp only [Tm.den, Prim.den_elemsRow, Pi.inf_apply, inf_Prop_eq, Relation.Comp, elemsDen, graph,
    exists_eq_left] at hy ⊢
  refine ⟨fun ⟨ys, hy, hm, hn⟩ => ?_, fun ⟨a, ⟨ha, hl⟩, hF⟩ => ?_⟩
  · obtain ⟨-, hys⟩ := (lamDen_iff _ _ _).1 hy
    obtain ⟨a, ha, hF⟩ := (hys d).1 hm
    refine ⟨a, ⟨(Obj.mem_elems _ _).2 ((Tm.setMem_iff ρ xs a).1 ha), fun a' ha' => ?_⟩, hF⟩
    obtain ⟨c', hc'⟩ := e1 a'
    rcases hn c' ((hys c').2 ⟨a', (Tm.setMem_iff ρ xs a').2 ((Obj.mem_elems _ _).1 ha'), hc'⟩) with hq | heq
    · exact .inl ⟨c', ⟨d, hF, .inl hq⟩, hc'⟩
    · exact .inl ⟨c', ⟨d, hF, .inr heq⟩, hc'⟩
  · obtain ⟨-, hys⟩ := (lamDen_iff _ _ _).1 hy
    refine ⟨Obj.elems t, hy, (hys d).2 ⟨a, (Tm.setMem_iff ρ xs a).2 ((Obj.mem_elems _ _).1 ha), hF⟩, fun c' hc' => ?_⟩
    obtain ⟨a', ha', hc'F⟩ := (hys c').1 hc'
    rcases hl a' ((Obj.mem_elems _ _).2 ((Tm.setMem_iff ρ xs a').1 ha')) with ⟨b', ⟨b, hb, hq⟩, hb'⟩ | heq
    · obtain rfl := hs _ _ _ hF hb
      obtain rfl := hs _ _ _ hc'F hb'
      exact hq
    · subst heq
      exact .inr (hs _ _ _ hF hc'F)

end Rel.Lang
