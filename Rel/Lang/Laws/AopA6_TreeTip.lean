module public import Rel.Lang.Laws.Lambek
public import Rel.Lang.ConvSpec @[expose] public section

/-! # Relator laws of a declared polynomial functor `G` (B&dM 5.1), read as the program elaborates `G(R)`

`G(R)` is `PF.map PF.tmAlg G fun _ => R`; `PF.map_den` reads it as `G.relator.map`, whose fields are the laws.
`Rel/Programs/Aop/A6_TreeTip.lean` states each as `theorem <name> … by Rel.Lang.Tm.<name>_den(G)` on `G(X) = N + X×X`,
the citation naming `G`, since no unifier recovers it from the unfolded `PF.map`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel

/-- Two relations between `G(A)` and `G(B)` are equal when they agree on every `toEl x`, `toEl y` (`PF.toEl_surj`). -/
theorem PF.rel_ext {b : Bool} (F : PF Obj b) {A B : Obj}
    {P Q : _root_.Rel (Obj.El (F.app fun _ => A)) (Obj.El (F.app fun _ => B))}
    (h : ∀ x y, P (F.toEl x) (F.toEl y) ↔ Q (F.toEl x) (F.toEl y)) : P = Q := by
  funext u v
  obtain ⟨x, rfl⟩ := F.toEl_surj u
  obtain ⟨y, rfl⟩ := F.toEl_surj v
  exact propext (h x y)

/-- **`G(𝟙) = 𝟙`**: `Relator.map_id`, `toEl` injective. -/
theorem Tm.gmapId_den {b : Bool} (F : PF Obj b) {A : Obj} (ρ : Val) :
    (PF.map PF.tmAlg F fun _ => (Tm.id : Tm A A)).den ρ = (Tm.id : Tm (F.app fun _ => A) _).den ρ :=
  F.rel_ext fun x y => by
    rw [F.map_den, show (Tm.id : Tm A A).den ρ = @Eq _ from rfl, PF.mapDen, F.relator.map_id]
    exact ⟨fun h => congrArg F.toEl h, fun h => F.toEl_injective h⟩

/-- **`G(R) G(S) = G(R S)`**: `Relator.map_comp`, the middle element some `toEl y`. -/
theorem Tm.gmapComp_den {b : Bool} (F : PF Obj b) {A B C : Obj} (R : Tm A B) (S : Tm B C) (ρ : Val) :
    (Tm.comp (PF.map PF.tmAlg F fun _ => R) (PF.map PF.tmAlg F fun _ => S)).den ρ =
      (PF.map PF.tmAlg F fun _ => Tm.comp R S).den ρ :=
  F.rel_ext fun x z => by
    rw [F.map_den, show (Tm.comp R S).den ρ = Relation.Comp (R.den ρ) (S.den ρ) from rfl, PF.mapDen,
      ← F.relator.map_comp]
    exact ⟨fun ⟨v, h1, h2⟩ => by
        obtain ⟨y, rfl⟩ := F.toEl_surj v
        exact ⟨y, (F.map_den R ρ x y).1 h1, (F.map_den S ρ y z).1 h2⟩,
      fun ⟨y, h1, h2⟩ => ⟨F.toEl y, (F.map_den R ρ x y).2 h1, (F.map_den S ρ y z).2 h2⟩⟩

/-- A summand `F(R) j` of `F(R)`'s converse as `convTm` builds it: `(R j)°` whole at a position (`R` closed, so
    `Tm.dem` false), else `j° F(R)°` with `c` the converse of `F(R)` (`(P Q)° = Q° P°`). -/
def PF.convIn {S : Obj} : {b : Bool} → (F : PF Obj b) → {σ τ : Nat → Obj} → ((i : Nat) → Tm (σ i) (τ i)) →
    Tm (F.app τ) (F.app σ) → Tm (F.app τ) S → Tm S (F.app σ)
  | _, .X i, _, _, R, _, j => .conv (.comp (R i) j)
  | _, _, _, _, _, c, j => .comp (.conv j) c

/-- `F(R)°` as `convTm` pushes it to closed leaves `R i`: `1` ↦ `𝟙`, `X i` ↦ `(R i)°`, `F₁×F₂` ↦
    `⟨π₁(F₁(R)° 𝟙), π₂(F₂(R)° 𝟙)⟩` (`convProj`, `π₁° = 𝟙π₁°`), `F₁+F₂` ↦ `(inl° F₁(R)… inl)° = (F₁(R) inl)° inl ∪ …`
    (`PF.convIn`). The program's `G(R)°` at closed leaves `R` is this term at every `F` (`PF.convTm_map`); it is
    written out structurally because `convTm` is well-founded and does not unfold in a cited lemma's statement. -/
def PF.mapConv : {b : Bool} → (F : PF Obj b) → {σ τ : Nat → Obj} → ((i : Nat) → Tm (σ i) (τ i)) →
    Tm (F.app τ) (F.app σ)
  | _, .one, _, _, _ => .id
  | _, .const _, _, _, _ => .id
  | _, .X i, _, _, R => .conv (R i)
  | _, .prod F G _, _, _, R => .pair (.comp .outl (.comp (F.mapConv R) .id)) (.comp .outr (.comp (G.mapConv R) .id))
  | _, .sum F G _, _, _, R =>
    .join (.comp (F.convIn R (F.mapConv R) .inl) .inl) (.comp (G.convIn R (G.mapConv R) .inr) .inr)

/-- A summand of `PF.mapConv` is the converse of `F(R) j`, given `c` the converse of `F(R)`. -/
theorem PF.convIn_den (ρ : Val) {S : Obj} {b : Bool} (F : PF Obj b) {σ τ : Nat → Obj} (R : (i : Nat) → Tm (σ i) (τ i))
    (c : Tm (F.app τ) (F.app σ)) (j : Tm (F.app τ) S) (hc : c.den ρ = ((PF.map PF.tmAlg F R).den ρ)°) :
    (F.convIn R c j).den ρ = ((PF.map PF.tmAlg F R).den ρ ≫ j.den ρ)° := by
  cases F <;> first | rfl | (show (j.den ρ)° ≫ c.den ρ = _; rw [hc, Relation.flip_comp])

/-- `PF.mapConv` denotes the converse of `PF.map`. -/
theorem PF.mapConv_den (ρ : Val) : ∀ {b : Bool} (F : PF Obj b) {σ τ : Nat → Obj} (R : (i : Nat) → Tm (σ i) (τ i)),
    (F.mapConv R).den ρ = ((PF.map PF.tmAlg F R).den ρ)°
  | _, .one, _, _, _ | _, .const _, _, _, _ =>
    funext fun _ => funext fun _ => propext ⟨Eq.symm, Eq.symm⟩
  | _, .X _, _, _, _ => rfl
  | _, .prod F G _, _, _, R => by
    show Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ ((F.mapConv R).den ρ ≫ 𝟙 _))
        (Core.Rel.graph Prod.snd ≫ ((G.mapConv R).den ρ ≫ 𝟙 _)) =
      (Core.Rel.rpair (Core.Rel.graph Prod.fst ≫ (PF.map PF.tmAlg F R).den ρ)
        (Core.Rel.graph Prod.snd ≫ (PF.map PF.tmAlg G R).den ρ))°
    rw [F.mapConv_den ρ R, G.mapConv_den ρ R, Relation.comp_eq, Relation.comp_eq]
    funext p q
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩ <;> exact ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩
  | _, .sum F G _, _, _, R => by
    show (_ ≫ _) ⊔ (_ ≫ _) = ((_ ≫ (_ ≫ _)) ⊔ (_ ≫ (_ ≫ _)))°
    erw [F.convIn_den ρ R _ _ (F.mapConv_den ρ R), G.convIn_den ρ R _ _ (G.mapConv_den ρ R)]
    funext x y
    exact propext ⟨fun h => h.elim (fun ⟨z, h, e⟩ => .inl ⟨z, e, h⟩) (fun ⟨z, h, e⟩ => .inr ⟨z, e, h⟩),
      fun h => h.elim (fun ⟨z, e, h⟩ => .inl ⟨z, h, e⟩) (fun ⟨z, e, h⟩ => .inr ⟨z, h, e⟩)⟩

/-- `convTm` makes `PF.convIn` of `F(R) j`, given it makes `PF.mapConv` of `F(R)` and `j°` of `j`. -/
theorem PF.convTm_convIn (δ : Dem) {S : Obj} {b : Bool} (F : PF Obj b) {σ τ : Nat → Obj}
    (R : (i : Nat) → Tm (σ i) (τ i)) (hR : ∀ i, (R i).dem δ [] = false) (j : Tm (F.app τ) S)
    (hj : convTm δ [] j = .ok (.conv j)) (h : convTm δ [] (PF.map PF.tmAlg F R) = .ok (F.mapConv R)) :
    convTm δ [] (Tm.comp (PF.map PF.tmAlg F R) j) = .ok (F.convIn R (F.mapConv R) j) := by
  cases F with
  | X i => exact convTm_of_false (hR i)
  | _ => rw [convTm.eq_def, if_neg (by simp [Tm.dem, PF.map, PF.tmAlg])]; dsimp only; rw [hj, h]; rfl

/-- `PF.mapConv` at closed leaves runs no row's lazy converse first: its only converse leaves are the closed `R i`. -/
theorem PF.mapConv_lazyHead (δ : Dem) {b : Bool} (F : PF Obj b) {σ τ : Nat → Obj} (R : (i : Nat) → Tm (σ i) (τ i))
    (hR : ∀ i, (R i).dem δ [] = false) : (F.mapConv R).lazyHead δ = false := by
  cases F with
  | X i => simp only [PF.mapConv, Tm.lazyHead, hR i, Bool.and_false]
  | _ => rfl

/-- **`convTm` makes `PF.mapConv` of `F(R)`** when every leaf `R i` is closed (`Tm.dem` false, so conversed whole):
    `F(R)` itself runs on demand at every other node, and `convTm` takes the branch `PF.mapConv` writes out. -/
theorem PF.convTm_map (δ : Dem) : ∀ {b : Bool} (F : PF Obj b) {σ τ : Nat → Obj} (R : (i : Nat) → Tm (σ i) (τ i)),
    (∀ i, (R i).dem δ [] = false) → convTm δ [] (PF.map PF.tmAlg F R) = .ok (F.mapConv R)
  | _, .one, _, _, _, _ | _, .const _, _, _, _, _ => by rw [convTm.eq_def]; rfl
  | _, .X i, _, _, _, hR => convTm_of_false (hR i)
  | _, .prod F G _, σ, _, R, hR => by
    have hF := F.convTm_map δ R hR
    have hG := G.convTm_map δ R hR
    -- each side reads its source through one projection: `convTm` fails on `π₁`, `convProj` gives `Zπᵢ°`
    have hl : convTm δ [] (Tm.comp (Tm.outl : Tm (.prod (F.app σ) (G.app σ)) _) (PF.map PF.tmAlg F R)) =
        .error "π₁" := by
      rw [convTm.eq_def, if_neg (by simp [Tm.dem])]; dsimp only; rw [hF, convTm.eq_def]; rfl
    have hr : convTm δ [] (Tm.comp (Tm.outr : Tm (.prod (F.app σ) (G.app σ)) _) (PF.map PF.tmAlg G R)) =
        .error "π₂" := by
      rw [convTm.eq_def, if_neg (by simp [Tm.dem])]; dsimp only; rw [hG, convTm.eq_def]; rfl
    have pl : convProj δ (Tm.comp (Tm.outl : Tm (.prod (F.app σ) (G.app σ)) _) (PF.map PF.tmAlg F R)) =
        .ok (.inl (.comp (F.mapConv R) .id)) := by
      rw [convProj.eq_def]; dsimp only; rw [hF]
      change (if (F.mapConv R).lazyHead δ = true then _ else _) = _
      rw [F.mapConv_lazyHead δ R hR, if_neg Bool.false_ne_true, convProj.eq_def]; rfl
    have pr : convProj δ (Tm.comp (Tm.outr : Tm (.prod (F.app σ) (G.app σ)) _) (PF.map PF.tmAlg G R)) =
        .ok (.inr (.comp (G.mapConv R) .id)) := by
      rw [convProj.eq_def]; dsimp only; rw [hG]
      change (if (G.mapConv R).lazyHead δ = true then _ else _) = _
      rw [G.mapConv_lazyHead δ R hR, if_neg Bool.false_ne_true, convProj.eq_def]; rfl
    show convTm δ [] (Tm.pair (Tm.comp Tm.outl (PF.map PF.tmAlg F R)) (Tm.comp Tm.outr (PF.map PF.tmAlg G R))) = _
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])]; dsimp only; rw [hl, hr]; dsimp only; rw [pl, pr]; rfl
  | _, .sum F G _, σ, τ, R, hR => by
    have jl := F.convTm_convIn δ R hR (Tm.inl : Tm _ (.sum (F.app τ) (G.app τ))) (by rw [convTm.eq_def]; rfl)
      (F.convTm_map δ R hR)
    have jr := G.convTm_convIn δ R hR (Tm.inr : Tm _ (.sum (F.app τ) (G.app τ))) (by rw [convTm.eq_def]; rfl)
      (G.convTm_map δ R hR)
    have sl : convTm δ [] (Tm.comp (Tm.conv (Tm.inl : Tm (F.app σ) (.sum (F.app σ) (G.app σ))))
        (Tm.comp (PF.map PF.tmAlg F R) (Tm.inl : Tm _ (.sum (F.app τ) (G.app τ))))) =
        .ok (.comp (F.convIn R (F.mapConv R) .inl) .inl) := by
      rw [convTm.eq_def, if_neg (by simp [Tm.dem])]; dsimp only; rw [jl, convTm.eq_def]; rfl
    have sr : convTm δ [] (Tm.comp (Tm.conv (Tm.inr : Tm (G.app σ) (.sum (F.app σ) (G.app σ))))
        (Tm.comp (PF.map PF.tmAlg G R) (Tm.inr : Tm _ (.sum (F.app τ) (G.app τ))))) =
        .ok (.comp (G.convIn R (G.mapConv R) .inr) .inr) := by
      rw [convTm.eq_def, if_neg (by simp [Tm.dem])]; dsimp only; rw [jr, convTm.eq_def]; rfl
    show convTm δ [] (Tm.join (Tm.comp (Tm.conv Tm.inl) (Tm.comp (PF.map PF.tmAlg F R) Tm.inl))
      (Tm.comp (Tm.conv Tm.inr) (Tm.comp (PF.map PF.tmAlg G R) Tm.inr))) = _
    rw [convTm.eq_def, if_neg (by simp [Tm.dem])]; dsimp only; rw [sl, sr]; rfl

/-- **`G(R)° = G(R°)`**, `G(R)°` as the program elaborates it (`PF.mapConv`): `Relator.map_recip`. -/
theorem Tm.gmapConv_den {b : Bool} (F : PF Obj b) {A B : Obj} (R : Tm A B) (ρ : Val) :
    (F.mapConv fun _ => R).den ρ = (PF.map PF.tmAlg F fun _ => Tm.conv R).den ρ := by
  rw [F.mapConv_den ρ]
  exact F.rel_ext fun y x => by
    rw [F.map_den, show (Tm.conv R).den ρ = (R.den ρ)° from rfl, PF.mapDen, F.relator.map_recip]
    exact F.map_den R ρ x y

/-- **`G(R ∩ S) ≤ G(R) ∩ G(S)`**, the lax half of `G` on meets: `MonoRelator.map_mono` at `R ∩ S ≤ R` and `⊑ S`. -/
theorem Tm.gmapMeet_den {b : Bool} (F : PF Obj b) {A B : Obj} (R S : Tm A B) (ρ : Val) :
    (PF.map PF.tmAlg F fun _ => Tm.meet R S).den ρ ≤
      (Tm.meet (PF.map PF.tmAlg F fun _ => R) (PF.map PF.tmAlg F fun _ => S)).den ρ := by
  refine fun u v h => ?_
  obtain ⟨x, rfl⟩ := F.toEl_surj u
  obtain ⟨y, rfl⟩ := F.toEl_surj v
  have h := (F.map_den (Tm.meet R S) ρ x y).1 h
  exact ⟨(F.map_den R ρ x y).2 ((F.relator.map_mono (fun _ _ h => h.1)) _ _ h),
    (F.map_den S ρ x y).2 ((F.relator.map_mono (fun _ _ h => h.2)) _ _ h)⟩

/-- **`G(R) 𝟙 ≤ 𝟙 G(R)`**: `𝟙` lax natural from `G` to itself, both sides `G(R)` (`comp_id`, `id_comp`). -/
theorem Tm.gmapIdLax_den {b : Bool} (F : PF Obj b) {A B : Obj} (R : Tm A B) (ρ : Val) :
    (Tm.comp (PF.map PF.tmAlg F fun _ => R) Tm.id).den ρ ≤ (Tm.comp Tm.id (PF.map PF.tmAlg F fun _ => R)).den ρ := by
  show Relation.Comp _ (@Eq _) ≤ Relation.Comp (@Eq _) _
  rw [Relation.comp_eq, Relation.eq_comp]

end Rel.Lang
