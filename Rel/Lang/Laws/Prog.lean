import Rel.Lang.Hom
import Rel.Lang.RelAttr
import Rel.Lang.Laws.Power
/-! Laws the `Rel.Prelude` calc rows cite, stated on `A ⟶ B = Rel A.El B.El` in the words of `Rel.Lang.Hom`.
A Mathlib or `Rel.Core` lemma joins by `attribute [rel law]`; a missing one is its own point-free lemma here, outside
`Rel.Programs`, because a program module may not declare a law. -/
open Rel Rel.Prog

attribute [rel law] inf_comm inf_le_left inf_le_right le_sup_left le_sup_right inf_of_le_left le_antisymm
  Relation.comp_eq Relation.eq_comp Relation.comp_assoc Relation.flip_comp flip_flip inf_le_inf inf_le_inf_left
  sup_le_sup inf_idem le_rfl le_refl le_inf GaloisConnection.monotone_u
-- the order of an object (`Rel.Lang.Obj.instLinearOrder`) and implication `⇨` are Mathlib's: `cor (· < ·)`, `R ⇨ S`
attribute [rel law] LT.lt LE.le GT.gt GE.ge HImp.himp
attribute [rel law] Core.Rel.modular Core.Rel.comp_mono Core.Rel.recip_mono Core.Rel.galois_rdiv Core.Rel.union_comp
  Core.Rel.mu_fix Core.Rel.mu_le Core.Rel.starLinear
-- dom's laws (Freyd §2.13); `dom ⊣ (· ≫ ⊤)` on the coreflexives gives its order laws `monotone_l`, `l_bot`, `l_sup`
attribute [rel law] Core.Rel.galois_dom_top Core.Rel.dom_comp_le Core.Rel.dom_comp_self Core.Rel.dom_comp_dom
  Core.Rel.dom_eq_id_of_id_le

namespace Rel.Prog
variable {A B : Obj}

/-- The body `X ↦ S ∪ R X` of a linear recursion is monotone, so `Core.Rel.mu_fix` applies to it. -/
@[rel law] theorem linBodyMono (R : A ⟶ A) (S : A ⟶ B) : Monotone fun X : A ⟶ B => S ⊔ R ≫ X :=
  fun _ _ h => sup_le_sup le_rfl (Core.Rel.comp_mono le_rfl h)

-- the fields of `Core.Relator`, so a calc step may cite `powerRelator.map_comp` and a body read `powerRelator.map`
attribute [rel law] Core.MonoRelator.map Core.MonoRelator.map_mono Core.Relator.toMonoRelator Core.Relator.map_id
  Core.Relator.map_comp Core.Relator.map_recip

/-- The power relator on `Obj` (Egli–Milner): `P(S)` relates two sets when each member of the target has an
    `S`-preimage in the source, and each of the source an `S`-image in the target. Its laws are `Rel.Lang.pDen`'s (the
    same body, associated the other way). -/
@[rel law] def powerRelator : Core.Relator Obj.El where
  F A := A.P
  map S := (elems ≫ «∋» ≫ S) / (elems ≫ «∋») ⊓ ((elems ≫ «∋» ≫ S°) / (elems ≫ «∋»))°
  map_mono h := by
    have h' := Rel.Lang.pDen_mono h
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h'
    exact h'
  map_id A := by
    have h := Rel.Lang.pDen_id (A := A)
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h
  map_comp R S := by
    have h := Rel.Lang.pDen_comp R S
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h.symm
  map_recip R := by
    have h := Rel.Lang.pDen_recip R
    simp only [Rel.Lang.pDen, Relation.comp_assoc] at h
    exact h

/-- `⦇e, f⦈ʳₚ` pointwise: the fold of `xs` from the seed `e(p)`. -/
theorem foldRP_iff {P : Obj} (e : P ⟶ B) (f : A × B ⟶ B) (xs : List A.El) (p : P.El) (b : B.El) :
    ⦇e, f⦈ʳₚ (xs, p) b ↔ xs.foldr (fun x (Q : B.El → Prop) b => ∃ c, Q c ∧ f (x, c) b) (e p) b := by
  have key : ∀ (xs : List A.El) (w : (P × B).El), foldR (⊤ ≫ ran ⟨𝟙, e⟩) ⟨π₂ ≫ π₁, (𝟙 × π₂) ≫ f⟩ xs w ↔
      xs.foldr (fun x (Q : B.El → Prop) b => ∃ c, Q c ∧ f (x, c) b) (e w.1) w.2 := by
    intro xs
    induction xs with
    | nil =>
      intro w
      refine (Rel.Lang.foldrDen_empty _ _ w).trans ?_
      simp only [ran, pair, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip, Core.Rel.rpair, List.foldr_nil]
      constructor
      · rintro ⟨_, rfl, _, -, _, -, rfl, _, ⟨rfl, h⟩, -⟩
        exact h
      · intro h
        exact ⟨w, rfl, (), ⟨w, trivial, rfl, w.1, ⟨rfl, h⟩, rfl, h⟩, w, trivial, rfl, w.1, ⟨rfl, h⟩, rfl, h⟩
    | cons x xs ih =>
      intro w
      refine (Rel.Lang.foldrDen_cons _ _ x xs w).trans ?_
      simp only [foldR] at ih
      simp only [ih]
      simp only [pair, prod, π₁, π₂, Relation.Comp, Core.Rel.rpair, Core.Rel.rprodMap, Core.Rel.graph, List.foldr_cons,
        Prod.exists, exists_eq_left]
      constructor
      · rintro ⟨_, c, hc, rfl, _, _, ⟨rfl, rfl⟩, hf⟩
        exact ⟨_, hc, hf⟩
      · rintro ⟨c, hc, hf⟩
        exact ⟨w.1, c, hc, rfl, x, c, ⟨rfl, rfl⟩, hf⟩
  simp only [foldRP, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip]
  simp only [key]
  simp only [π₁, π₂, Core.Rel.graph, Prod.exists, exists_eq_left]
  constructor
  · rintro ⟨_, _, ⟨rfl, h⟩, rfl⟩
    exact h
  · intro h
    exact ⟨p, b, ⟨rfl, h⟩, rfl⟩

/-- The universal property of `⦇e, f⦈ʳₚ` (AOP §3.5 Thm 3.1): it is the one `h` with `h([], p) = e(p)` and
    `h(x :: xs, p) = f(x, h(xs, p))`, the parameter distributed to the tail by `⟨π₁π₁, ⟨π₁π₂, π₂⟩⟩`. -/
@[rel law] theorem foldRP_up {P : Obj} (e : P ⟶ B) (f : A × B ⟶ B) (h : A.L × P ⟶ B) :
    h = ⦇e, f⦈ʳₚ ↔ ((Λ (⊥ : Obj.one ⟶ A) ≫ elems) × 𝟙) ≫ h = π₂ ≫ e ∧
      (cons × 𝟙) ≫ h = ⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × h) ≫ f := by
  have hnil : ∀ (X : A.L × P ⟶ B) u p b, (((Λ (⊥ : Obj.one ⟶ A) ≫ elems) × 𝟙) ≫ X) (u, p) b ↔ X ([], p) b := by
    intro X u p b
    have hn : ∀ a, Rel.Lang.lamDen (⊥ : Obj.one ⟶ A) u a ↔ a = [] := fun a => by
      rw [Rel.Lang.lamDen_iff]
      constructor
      · rintro ⟨-, h⟩
        exact List.eq_nil_iff_forall_not_mem.2 fun b hb => ((h b).1 hb : False)
      · rintro rfl
        exact ⟨List.Pairwise.nil, fun b => by simp⟩
    simp only [Λ_elems]
    simp only [prod, Relation.Comp, Core.Rel.rprodMap, Prod.exists, hn]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      exact h
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  have hcons : ∀ (X : A.L × P ⟶ B) x xs p b, ((cons × 𝟙) ≫ X) ((x, xs), p) b ↔ X (x :: xs, p) b := by
    intro X x xs p b
    simp only [prod, cons, Relation.Comp, Core.Rel.rprodMap, Core.Rel.graph, Prod.exists]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      exact h
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  have hd : ∀ (X : A.L × P ⟶ B) x xs p b,
      (⟨π₁ ≫ π₁, ⟨π₁ ≫ π₂, π₂⟩⟩ ≫ (𝟙 × X) ≫ f) ((x, xs), p) b ↔ ∃ c, X (xs, p) c ∧ f (x, c) b := by
    intro X x xs p b
    simp only [prod, pair, π₁, π₂, Relation.Comp, Core.Rel.rprodMap, Core.Rel.rpair, Core.Rel.graph, Prod.exists]
    constructor
    · rintro ⟨_, _, _, ⟨⟨_, _, h1, rfl⟩, ⟨_, _, h2, rfl⟩, rfl⟩, _, c, ⟨rfl, hX⟩, hf⟩
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨-, rfl⟩ := h2
      exact ⟨c, hX, hf⟩
    · rintro ⟨c, hX, hf⟩
      exact ⟨x, xs, p, ⟨⟨x, xs, rfl, rfl⟩, ⟨x, xs, rfl, rfl⟩, rfl⟩, x, c, ⟨rfl, hX⟩, hf⟩
  constructor
  · rintro rfl
    refine ⟨funext fun w => funext fun b => propext ?_, funext fun w => funext fun b => propext ?_⟩
    · obtain ⟨u, p⟩ := w
      rw [hnil, foldRP_iff]
      simp only [π₂, Relation.Comp, Core.Rel.graph, exists_eq_left, List.foldr_nil]
    · obtain ⟨⟨x, xs⟩, p⟩ := w
      rw [hcons, hd, foldRP_iff]
      exact exists_congr fun c => and_congr_left' (foldRP_iff e f xs p c).symm
  · rintro ⟨h1, h2⟩
    funext w b
    obtain ⟨xs, p⟩ := w
    apply propext
    rw [foldRP_iff]
    induction xs generalizing b with
    | nil =>
      rw [← hnil h () p b, Iff.of_eq (congrFun (congrFun h1 ((), p)) b)]
      simp only [π₂, Relation.Comp, Core.Rel.graph, exists_eq_left, List.foldr_nil]
    | cons x xs ih =>
      rw [← hcons h x xs p b, Iff.of_eq (congrFun (congrFun h2 ((x, xs), p)) b), hd]
      simp only [ih, List.foldr_cons]

/-- Fusion for `⦇e, f⦈ʳₚ`: `k` after the fold folds into the seed when it commutes with the step. -/
@[rel law] theorem foldRP_fusion {P C : Obj} (e : P ⟶ B) (f : A × B ⟶ B) (k : B ⟶ C) (g : A × C ⟶ C)
    (hk : f ≫ k = (𝟙 × k) ≫ g) : ⦇e, f⦈ʳₚ ≫ k = ⦇e ≫ k, g⦈ʳₚ := by
  obtain ⟨h1, h2⟩ := (foldRP_up e f _).1 rfl
  refine (foldRP_up _ _ _).2 ⟨?_, ?_⟩
  · rw [← Relation.comp_assoc, h1, Relation.comp_assoc]
  · have hp : ∀ X : A.L × P ⟶ B, (𝟙 × X) ≫ (𝟙 × k) ≫ g = (𝟙 × (X ≫ k)) ≫ g := fun X => by
      rw [← Relation.comp_assoc]
      simp only [prod, Core.BiRelator.prod.map_comp, Relation.comp_eq]
    rw [← Relation.comp_assoc, h2, Relation.comp_assoc, Relation.comp_assoc, hk, hp]

-- the fields of `Core.BiRelator`, so a calc step may cite `sumRelator.map_comp` and a body read `sumRelator.map`
attribute [rel law] Core.BiRelator.map Core.BiRelator.map_mono Core.BiRelator.map_id Core.BiRelator.map_comp
  Core.BiRelator.map_recip

/-- The sum relator on `Obj`: `R ⊕ S = [R inl, S inr]`, `Sum.LiftRel R S` on the carriers
    (`Core.Rel.junc_inl_inr_eq_liftRel`), so its laws are `Core.BiRelator.sum`'s. -/
@[rel law] def sumRelator : Core.BiRelator Obj.El where
  F := Obj.sum
  map R S := junc (R ≫ inl) (S ≫ inr)
  map_mono h h' := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_mono h h'
  map_id A C := by simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_id A.El C.El
  map_comp R S R' S' := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_comp R S R' S'
  map_recip R S := by
    simp only [junc, inl, inr, Core.Rel.junc_inl_inr_eq_liftRel]; exact Core.BiRelator.sum.map_recip R S

@[inherit_doc sumRelator] scoped[Rel.Prelude] infixr:30 " ⊕ " => Rel.Prog.sumRelator.map

/-! ### Division (the allegory's, Freyd §2.31): AOP §7.1 `min R = ∈ ∩ (R / ∋)` and its forms -/

/-- `S ∩ (R / S)°`, AOP's `min` with `S` for `∋`: `b` of `S(x)` with `R b c` for every `c` of `S(x)`, is `S` less
    the `b` that pair with some `c` of `S(x)` outside `R` (`cor(R) = dom(π₁R ∩ π₂)` expanded). -/
@[rel law] theorem inf_rdiv_eq_diff (R : B ⟶ B) (S : A ⟶ B) :
    S ⊓ (R / S)° = S - ⟨S, S⟩ ≫ (𝟙 - dom (π₁ ≫ R ⊓ π₂)) ≫ π₁ := by
  funext x b
  apply propext
  simp only [dom, pair, π₁, π₂, flip, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, Core.Rel.rdiv_apply,
    Pi.inf_apply, Pi.sdiff_apply, inf_Prop_eq, sdiff_eq, Pi.compl_apply, compl_iff_not, Prod.exists, Prod.mk.injEq,
    exists_eq_left, not_exists, not_and]
  refine and_congr_right fun hb => Iff.intro ?_ ?_
  · rintro h x₁ x₂ ⟨-, h₂⟩ y z ⟨⟨rfl, rfl⟩, hn⟩ rfl
    exact hn (And.intro rfl rfl) _ (And.intro (h _ h₂) rfl) (h _ h₂) rfl
  · intro h c hc
    refine Classical.byContradiction fun hr => h b c (And.intro hb hc) b c (And.intro (And.intro rfl rfl) ?_) rfl
    rintro - _ ⟨hR, rfl⟩ - -
    exact hr hR

/-- The row `est` at the pair test `cor(R)` is AOP's `min (R ∪ 𝟙) = ∋ ∩ ((R ∪ 𝟙) / ∋)°` (`Prim.den_estRow`). -/
@[rel law] theorem Row.est_cor (R : B ⟶ B) : Row.est (dom (π₁ ≫ R ⊓ π₂)) = ∋ ⊓ ((R ⊔ 𝟙) / ∋)° := by
  funext xs b
  apply propext
  rw [Row.est, Rel.Lang.estDen_iff]
  simp only [dom, π₁, π₂, flip, Relation.Comp, Core.Rel.graph, Core.Rel.rdiv_apply, «∋», Pi.inf_apply, inf_Prop_eq,
    Pi.sup_apply, sup_Prop_eq, Lang.memDen, Lang.listMem, true_and, exists_eq_left, not_exists, not_and]
  refine and_congr_right fun _ => forall₂_congr fun c _ => Iff.intro ?_ ?_
  · intro h
    by_cases e : c = b
    · exact Or.inr e.symm
    · refine Or.inl (Classical.byContradiction fun hr => h e ?_)
      rintro _ ⟨hR, rfl⟩ - -
      exact hr hR
  · intro h hne hall
    rcases h with hR | rfl
    · exact hall c (And.intro hR rfl) hR rfl
    · exact hne rfl

end Rel.Prog
