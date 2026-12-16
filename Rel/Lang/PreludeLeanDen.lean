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

/-- **filter-le-spec** (knap_laws_step2, companion (8.4.2a) step 6, p.96): the prelude `filter p` of a coreflexive `p`
    refines the specification word `Sorting.spec.filter p` (the sublist of the `p`-elements), so Theorem 8.2's laws
    (8.9) hold of it; the spec is a prefixed point of the fold's step (`mu_le`). -/
theorem filterSpec {p : A ⟶ A} (hp : p ≤ 𝟙) : (filter p : A.L ⟶ A.L) ≤ Core.Sorting.spec.filter p := by
  unfold filter snoc cat nil
  rw [Prog.snocRow, Prog.nilGraph]
  simp only [rel_den, rel_hom]
  show Lang.foldDen _ _ ≤ _
  rw [Lang.foldDen_eq_fold]
  refine Core.Rel.mu_le ?_
  rintro l m ⟨s, hs, t, ht, hm⟩
  rcases s with ⟨⟩ | ⟨(xs : List A.El), (a : A.El)⟩ <;> rcases t with ⟨⟩ | ⟨(ys : List A.El), (b : A.El)⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at ht
  · have hs : l = [] := hs
    subst hs
    simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip] at hm
    obtain rfl | ⟨_, hq, _⟩ := hm
    · exact ⟨List.Sublist.slnil, fun x => by simp⟩
    · exact (Sum.inl_ne_inr hq).elim
  · exact (Sum.not_liftRel_inl_inr ht).elim
  · exact (Sum.not_liftRel_inr_inl ht).elim
  · obtain ⟨hX, hab⟩ := Sum.liftRel_inr_inr.1 ht
    have hab : b = a := hab.symm
    subst hab
    have hX : ys.Sublist xs ∧ ∀ x, x ∈ ys ↔ x ∈ xs ∧ p x x := hX
    have hs : l = xs ++ [b] := hs
    subst hs
    simp [Lang.foldH, Core.Rel.junc, Core.Rel.inl, Core.Rel.inr, Core.Rel.graph, flip] at hm
    obtain ⟨q, hq, h⟩ := hm
    obtain rfl : q = (ys, b) := (Sum.inr_injective hq).symm
    have hpa : ∀ {c}, p b c → p b b := fun hc => (hp _ _ hc).symm ▸ hc
    rcases h with ⟨r, ⟨rfl, ⟨_, rfl, c, hc, _⟩⟩, rfl⟩ | ⟨r, ⟨rfl, hn⟩, rfl⟩
    · refine ⟨hX.1.append (List.Sublist.refl _), fun x => ?_⟩
      simp only [List.mem_append, List.mem_singleton, hX.2 x]
      constructor
      · rintro (h | rfl)
        exacts [⟨Or.inl h.1, h.2⟩, ⟨Or.inr rfl, hpa hc⟩]
      · rintro ⟨h | rfl, hx⟩
        exacts [Or.inl ⟨h, hx⟩, Or.inr rfl]
    · refine ⟨hX.1.trans (List.sublist_append_left _ _), fun x => ?_⟩
      simp only [List.mem_append, List.mem_singleton, hX.2 x]
      constructor
      · rintro ⟨h, hx⟩
        exact ⟨Or.inl h, hx⟩
      · rintro ⟨h | rfl, hx⟩
        exacts [⟨h, hx⟩, absurd ⟨_, rfl, _, hx, _, hx, rfl⟩ hn]

end Rel.Prelude
