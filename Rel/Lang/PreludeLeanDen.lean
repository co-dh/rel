import Rel.Programs.Prelude.Lean
import Rel.Lang.Laws.PermConv

/-! The meanings of the rows a Lean-prelude definition runs as (`Prim.isDef`), stated as that definition, in the
    simp set `rel_den`: a program's `den` then meets the definition where its run term holds the row. Not in the
    prelude module itself, whose declarations are Rel only (`progLinter`). Also the pointwise laws of a prelude word
    that a calc cites (`tails` is `List.tails`, and its unfold on a non-empty list). -/

namespace Rel.Prelude
open Rel Rel.Prog

variable {A : Obj}

/-- `perm = bagify bagify°`: the arrays `perm` relates are those with one bag (`permDen_iff`, `bagify_perm`); the
    bridge by which a `perm` step of B&dM §6.6 is a law of the surjective map `bagify`. -/
@[rel law] theorem permBag : (perm : A.L ⟶ A.L) = bagify ≫ bagify° := by
  unfold perm snoc cat
  rw [Prog.snocRow, Prog.catRow]
  unfold nil
  rw [Prog.nilGraph]
  simp only [rel_den, rel_hom]
  refine Eq.trans ?_ ((Core.Rel.ext fun xs ys => Lang.permDen_iff xs ys).trans Lang.bagify_perm.symm)
  refine Core.Rel.ext fun xs ys => ?_
  unfold Lang.permDen
  rw [Lang.foldDen_iff, Lang.foldDen_iff]
  simp [Lang.nilDen, Core.Rel.graph, Function.flip_def]

/-- `perm ∋ = ∋`: a permutation has the members of the array (B&dM p.155 `b inlist x ⟺ b inlist perm(x)`); pointwise
    as `snocBagify`, since the list `∋` does not factor through `bagify` (`List.Perm.mem_iff`). -/
@[rel law] theorem permMem : (perm : A.L ⟶ A.L) ≫ «∋» = «∋» := by
  rw [permBag]
  change (Lang.bagifyDen ≫ Lang.bagifyDen°) ≫ _ = _
  rw [Lang.bagify_perm]
  exact Core.Rel.ext fun xs a => ⟨fun ⟨_, hp, h⟩ => (hp.mem_iff (a := a)).2 h, fun h => ⟨xs, List.Perm.refl _, h⟩⟩

/-- `perm° = perm`: `perm = bagify bagify°` is its own converse. -/
@[rel law] theorem permRecip : (perm : A.L ⟶ A.L)° = perm := by rw [permBag]; exact Relation.flip_comp

/-- `cor C (𝟙 × T) ⊑ (𝟙 × T) cor C` when `C T ⊑ C`: moving `T` over the second component keeps the pairs of `C`
    (B&dM p.155 `check'_perm`, one `cor` at a time); the domain law, then the modular law at `π₂`, `T°`, `π₁ C`. -/
theorem corProdComm {B : Obj} {C : A ⟶ B} {T : B ⟶ B} (h : C ≫ T ≤ C) : cor C ≫ (𝟙 × T) ≤ (𝟙 × T) ≫ cor C := by
  have h3 : (𝟙° × T°) ≫ (π₁ ≫ C ⊓ π₂) ≤ π₁ ≫ C ⊓ π₂ ≫ T° := le_inf
    (calc _ ≤ (𝟙° × T°) ≫ π₁ ≫ C := Core.Rel.comp_mono le_rfl inf_le_left
      _ = ((𝟙° × T°) ≫ π₁) ≫ C := (Relation.comp_assoc ..).symm
      _ ≤ (π₁ ≫ 𝟙°) ≫ C := Core.Rel.comp_mono (prodCompFst _ _) le_rfl
      _ = π₁ ≫ C := by rw [Std.Symm.flip_eq, Relation.comp_eq])
    ((Core.Rel.comp_mono le_rfl inf_le_right).trans (prodCompSnd _ _))
  have h5 : (π₂ ⊓ (π₁ ≫ C) ≫ T) ≫ T° ≤ (π₁ ≫ C ⊓ π₂) ≫ T° := Core.Rel.comp_mono
    (calc π₂ ⊓ (π₁ ≫ C) ≫ T = π₂ ⊓ π₁ ≫ C ≫ T := by rw [Relation.comp_assoc]
      _ ≤ π₂ ⊓ π₁ ≫ C := inf_le_inf_left _ (Core.Rel.comp_mono le_rfl h)
      _ = π₁ ≫ C ⊓ π₂ := inf_comm _ _) le_rfl
  exact calc cor C ≫ (𝟙 × T) ≤ (𝟙 × T) ≫ dom ((𝟙° × T°) ≫ (π₁ ≫ C ⊓ π₂)) := Core.Rel.dom_comp_le_comp_dom _ _
    _ ≤ (𝟙 × T) ≫ dom (π₁ ≫ C ⊓ π₂ ≫ T°) := by gcongr; unfold dom; gcongr
    _ ≤ (𝟙 × T) ≫ dom ((π₂ ⊓ (π₁ ≫ C) ≫ T) ≫ T°) := by
        gcongr; unfold dom; gcongr <;> exact (inf_comm _ _).le.trans (Core.Rel.modular π₂ T° _)
    _ ≤ (𝟙 × T) ≫ dom ((π₁ ≫ C ⊓ π₂) ≫ T°) := by gcongr; unfold dom; gcongr
    _ ≤ (𝟙 × T) ≫ cor C := Core.Rel.comp_mono le_rfl (Core.Rel.dom_comp_le _ _)

/-- The row `sum` at `long` is the fold `sum`: a call to `sum` runs as the row, so its `den` meets `sumAt`. -/
@[rel_den] theorem sumAt_long : Lang.sumAt Obj.long = sum := by
  rw [Lang.sumAt, Lang.sumDen_fold (by decide)]; unfold sum; simp only [rel_den, rel_hom]
  funext xs w; apply propext; rw [Lang.foldDen_start, Lang.foldDen_start]
  refine exists_congr fun v => and_congr_left' ?_
  simp [Singleton.singleton, lit]; rfl

/-- The row `τ` then `setify` is `τ` (`Λ 𝟙`): a call to `τ` runs as the row, so its `den` meets the row's singleton.
    Stated at `τ`'s body, which the `den` simp unfolds. -/
theorem tau_den : Relation.Comp (Core.Rel.graph fun a : A.El => ([a] : (Obj.arr A).El))
    (Relation.Comp (Lang.lamDen (Lang.memDen (A := A))) (flip Lang.elemsDen)) = Relation.Comp (Lang.lamDen (@Eq A.El)) (flip Lang.elemsDen) := by
  funext a s; apply propext
  constructor
  · rintro ⟨_, h1, h⟩; cases h1
    exact (Lang.lamSet_iff _ _ _).2 fun b => ((Lang.lamSet_iff _ _ _).1 h b).trans (List.mem_singleton.trans eq_comm)
  · intro h
    exact ⟨[a], rfl, (Lang.lamSet_iff _ _ _).2 fun b => ((Lang.lamSet_iff _ _ _).1 h b).trans (List.mem_singleton.trans eq_comm).symm⟩

/-- `tau_den` as a simproc: its `graph` binder type `Obj.El ?A` does not unify with the reduced
`List …` simp meets, so `A` is read off `memDen` instead. -/
simproc [rel_den] tauDen (Relation.Comp _ _) :=
  fun e => do
    let_expr Relation.Comp _ _ _ g r := e | return .continue
    unless g.isAppOf ``Core.Rel.graph do return .continue
    let_expr Relation.Comp _ _ _ l _ := r | return .continue
    let_expr Lang.lamDen _ _ m := l | return .continue
    let_expr Lang.memDen A := m | return .continue
    let pf ← Lean.Meta.mkAppOptM ``tau_den #[A]
    let some (_, lhs, rhs) := (← Lean.Meta.inferType pf).eq? | return .continue
    unless ← Lean.Meta.isDefEq lhs e do return .continue
    return .visit { expr := rhs, proof? := pf }

/-- `tails` is Mathlib's `List.tails`. -/
theorem tails_iff (xs : List A.El) (ys : List (List A.El)) : (tails : A.L ⟶ A.L.L) xs ys ↔ ys = xs.tails := by
  rw [tails, foldR_iff]
  induction xs generalizing ys with
  | nil =>
    rw [List.foldr_nil, tauRow]
    simp only [Relation.Comp, Core.Rel.graph, List.tails]
    rw [nil, Λ_elems]
    simp only [Rel.Lang.lamDen_iff]
    constructor
    · rintro ⟨b, ⟨-, h⟩, rfl⟩
      rw [List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)]
    · rintro rfl
      exact ⟨[], ⟨List.Pairwise.nil, fun b => by simp⟩, rfl⟩
  | cons x xs ih =>
    rw [List.foldr_cons]
    simp only [ih, exists_eq_left]
    cases xs <;> simp [Relation.Comp, Core.Rel.graph, Prog.pair, Core.Rel.rpair, cons, π₁, π₂, «at», List.tails]

/-- B&dM p.127 (`row-rec`'s first reason): on a non-empty list, `tails = ⟨𝟙, tail tails⟩ cons`. -/
@[rel law] theorem tailsUnfold : (dom («at» 0) ≫ tails : A.L ⟶ A.L.L) = dom («at» 0) ≫ ⟨𝟙, tail ≫ tails⟩ ≫ cons := by
  have htl : ∀ (x : A.El) (xs b : List A.El), (tail : A.L ⟶ A.L) (x :: xs) b ↔ b = xs := fun x xs b => by
    simp only [tail, cons, π₂, dom]
    simp [Relation.Comp, Core.Rel.graph, flip, sdiff]
    constructor
    · rintro (rfl | ⟨h, h'⟩)
      · rfl
      · exact absurd h.symm (h' h)
    · rintro rfl
      exact Or.inl rfl
  rw [nonEmptyRow]
  funext xs ys
  simp only [Relation.Comp, tails_iff]
  rcases xs with _ | ⟨x, xs⟩
  · simp
  · simp [Prog.pair, Core.Rel.rpair, Relation.Comp, tails_iff, cons, Core.Rel.graph, htl, List.tails]

end Rel.Prelude
