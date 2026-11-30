import Rel.Lang.Laws.Lambek

/-! # Relator laws of a declared polynomial functor `G` (B&dM 5.1), read as the program elaborates `G(R)`

`G(R)` is `PF.map PF.tmAlg G fun _ => R`; `PF.map_den` reads it as `G.relator.map`, whose fields are the laws.
`Rel/Programs/Aop/A6_TreeTip.lean` states each as `theorem <name> … by Rel.Lang.Tm.<name>_den(G)` on `G(X) = N + X×X`,
the citation naming `G`, since no unifier recovers it from the unfolded `PF.map`. -/

namespace Rel.Lang
open scoped Rel.Core.Rel

/-- Two relations between `G(A)` and `G(B)` are equal when they agree on every `toEl x`, `toEl y` (`PF.toEl_surj`). -/
theorem PF.rel_ext {b : Bool} (F : PF Obj b) {A B : Obj}
    {P Q : Core.Rel (Obj.El (F.app fun _ => A)) (Obj.El (F.app fun _ => B))}
    (h : ∀ x y, P (F.toEl x) (F.toEl y) ↔ Q (F.toEl x) (F.toEl y)) : P = Q := by
  funext u v
  obtain ⟨x, rfl⟩ := F.toEl_surj u
  obtain ⟨y, rfl⟩ := F.toEl_surj v
  exact propext (h x y)

/-- **`G(𝟙) = 𝟙`**: `Relator.map_id`, `toEl` injective. -/
theorem Tm.gmapId_den {b : Bool} (F : PF Obj b) {A : Obj} (ρ : Val) :
    (PF.map PF.tmAlg F fun _ => (Tm.id : Tm A A)).den ρ = (Tm.id : Tm (F.app fun _ => A) _).den ρ :=
  F.rel_ext fun x y => by
    rw [F.map_den, show (Tm.id : Tm A A).den ρ = Core.Rel.id _ from rfl, PF.mapDen, F.relator.map_id]
    exact ⟨fun h => congrArg F.toEl h, fun h => F.toEl_injective h⟩

/-- **`G(R) G(S) = G(R S)`**: `Relator.map_comp`, the middle element some `toEl y`. -/
theorem Tm.gmapComp_den {b : Bool} (F : PF Obj b) {A B C : Obj} (R : Tm A B) (S : Tm B C) (ρ : Val) :
    (Tm.comp (PF.map PF.tmAlg F fun _ => R) (PF.map PF.tmAlg F fun _ => S)).den ρ =
      (PF.map PF.tmAlg F fun _ => Tm.comp R S).den ρ :=
  F.rel_ext fun x z => by
    rw [F.map_den, show (Tm.comp R S).den ρ = Core.Rel.comp (R.den ρ) (S.den ρ) from rfl, PF.mapDen,
      ← F.relator.map_comp]
    exact ⟨fun ⟨v, h1, h2⟩ => by
        obtain ⟨y, rfl⟩ := F.toEl_surj v
        exact ⟨y, (F.map_den R ρ x y).1 h1, (F.map_den S ρ y z).1 h2⟩,
      fun ⟨y, h1, h2⟩ => ⟨F.toEl y, (F.map_den R ρ x y).2 h1, (F.map_den S ρ y z).2 h2⟩⟩

/-- **`G(R)° = G(R°)`**: `Relator.map_recip`. -/
theorem Tm.gmapConv_den {b : Bool} (F : PF Obj b) {A B : Obj} (R : Tm A B) (ρ : Val) :
    (Tm.conv (PF.map PF.tmAlg F fun _ => R)).den ρ = (PF.map PF.tmAlg F fun _ => Tm.conv R).den ρ :=
  F.rel_ext fun y x => by
    rw [F.map_den, show (Tm.conv R).den ρ = (R.den ρ)° from rfl, PF.mapDen, F.relator.map_recip]
    exact F.map_den R ρ x y

/-- **`G(R ∩ S) ⊑ G(R) ∩ G(S)`**, the lax half of `G` on meets: `MonoRelator.map_mono` at `R ∩ S ⊑ R` and `⊑ S`. -/
theorem Tm.gmapMeet_den {b : Bool} (F : PF Obj b) {A B : Obj} (R S : Tm A B) (ρ : Val) :
    (PF.map PF.tmAlg F fun _ => Tm.meet R S).den ρ ⊑
      (Tm.meet (PF.map PF.tmAlg F fun _ => R) (PF.map PF.tmAlg F fun _ => S)).den ρ := by
  refine Core.Rel.le_iff.2 fun u v h => ?_
  obtain ⟨x, rfl⟩ := F.toEl_surj u
  obtain ⟨y, rfl⟩ := F.toEl_surj v
  have h := (F.map_den (Tm.meet R S) ρ x y).1 h
  exact ⟨(F.map_den R ρ x y).2 (Core.Rel.le_iff.1 (F.relator.map_mono (Core.Rel.le_iff.2 fun _ _ h => h.1)) _ _ h),
    (F.map_den S ρ x y).2 (Core.Rel.le_iff.1 (F.relator.map_mono (Core.Rel.le_iff.2 fun _ _ h => h.2)) _ _ h)⟩

/-- **`G(R) 𝟙 ⊑ 𝟙 G(R)`**: `𝟙` lax natural from `G` to itself, both sides `G(R)` (`comp_id`, `id_comp`). -/
theorem Tm.gmapIdLax_den {b : Bool} (F : PF Obj b) {A B : Obj} (R : Tm A B) (ρ : Val) :
    (Tm.comp (PF.map PF.tmAlg F fun _ => R) Tm.id).den ρ ⊑ (Tm.comp Tm.id (PF.map PF.tmAlg F fun _ => R)).den ρ := by
  show Core.Rel.comp _ (Core.Rel.id _) ⊑ Core.Rel.comp (Core.Rel.id _) _
  rw [Core.Rel.comp_id, Core.Rel.id_comp]; exact Core.Rel.le_refl _

end Rel.Lang
