import Rel.Lang.PreludeLeanDen
import Rel.Lang.Laws.Lambek

/-! # Den bridge of the bitonic tours (AOP §8.6): Theorem 8.2 at their data

Companion §8.6 (tour-defn, tour-mono, tour-laws; B&dM pp.211-215, freyd `AOP/A8_6_Tour.lean`). A journey is a
cons-list of cities of length at least two, `μ(F)` at `F(X) = (C × C) + C × X` (`plusF (C × C) C`, start object
`C × C` apart from the element object `C`), so its initial algebra is `PF.initial` on `Obj.fix`; a tour is a pair of
journeys. The cost is a parameter whose two facts the book reads off it (p.215, freyd `cost_dropl`, `cost_dropr`)
are premises. The thinning order is freyd's `Q ≜ R ∩ next₂ next₂° ∩ head₂ head₂°`: the book's `Q` without the
`head₂` conjunct is refuted there (`tour_mono_dropl_Q_false`). -/

namespace Rel.Programs.Bitonic
open Rel Rel.Prog Rel.Prelude

variable {C : Obj}

/-- `F(X) = (C × C) + C × X`, the base functor of journeys -/
abbrev JF (C : Obj) : Lang.PF Obj true := Lang.plusF (C.prod C) C
/-- a journey: `μ(F)`, `[a, b]` being `wrap (a, b)` -/
abbrev Journey (C : Obj) : Obj := .fix (JF C)
/-- a bitonic tour: the outward journey and the return -/
abbrev Tour (C : Obj) : Obj := (Journey C).prod (Journey C)

/-- `α°` read as a function: `α` is a bijection (Lambek, `PF.alpha_injective`, `PF.alpha_surjective`) -/
noncomputable def out (x : (Journey C).El) : (C.El × C.El) ⊕ (C.El × (Journey C).El) :=
  Classical.choose ((JF C).alpha_surjective x)

theorem alpha_out (x : (Journey C).El) : (JF C).alpha (out x) = x := Classical.choose_spec ((JF C).alpha_surjective x)

theorem out_alpha (s : (JF C).El (Journey C).El) : out ((JF C).alpha s) = s :=
  (JF C).alpha_injective (alpha_out _)

/-- `wrap (a, b) = [a, b]` -/
def wrap (p : C.El × C.El) : (Journey C).El := (JF C).alpha (.inl p)
/-- `cons (a, x) = [a] ⧺ x` -/
def cons (a : C.El) (x : (Journey C).El) : (Journey C).El := (JF C).alpha (.inr (a, x))

/-- tour-defn: `head = α° [π₁, π₁]` -/
noncomputable def head (x : (Journey C).El) : C.El := Sum.elim (·.1) (·.1) (out x)
/-- tour-defn: `next = α° [π₂, π₂ head]`, the second city -/
noncomputable def next (x : (Journey C).El) : C.El := Sum.elim (·.2) (fun q => head q.2) (out x)
/-- tour-defn: `replaceHead = (𝟙 × α°) dist (F(π₂)) α`, the first city replaced by `a` -/
noncomputable def replaceHead (a : C.El) (x : (Journey C).El) : (Journey C).El :=
  Sum.elim (fun p => wrap (a, p.2)) (fun q => cons a q.2) (out x)

theorem out_wrap (p : C.El × C.El) : out (wrap p) = .inl p := out_alpha _
theorem out_cons (a : C.El) (x : (Journey C).El) : out (cons a x) = .inr (a, x) := out_alpha _

theorem head_cons (a : C.El) (x : (Journey C).El) : head (cons a x) = a := by simp [head, out_cons]
theorem next_cons (a : C.El) (x : (Journey C).El) : next (cons a x) = head x := by simp [next, out_cons]

theorem head_replaceHead (a : C.El) (x : (Journey C).El) : head (replaceHead a x) = a := by
  unfold replaceHead; rcases out x with p | q <;> simp [head, out_wrap, out_cons]

theorem next_replaceHead (a : C.El) (x : (Journey C).El) : next (replaceHead a x) = next x := by
  unfold replaceHead next; rcases out x with p | q <;> simp [out_wrap, out_cons]

/-- tour-defn: `start (a, b) = ([a, b], [a, b])` -/
def start (p : C.El × C.El) : (Tour C).El := (wrap p, wrap p)
/-- tour-defn: `dropl (a, (x, y)) = (replaceHead (a, x), [a] ⧺ y)` -/
noncomputable def dropl (a : C.El) (t : (Tour C).El) : (Tour C).El := (replaceHead a t.1, cons a t.2)
/-- tour-defn: `dropr (a, (x, y)) = ([a] ⧺ x, replaceHead (a, y))` -/
noncomputable def dropr (a : C.El) (t : (Tour C).El) : (Tour C).El := (cons a t.1, replaceHead a t.2)

/-- the two arms of the specification step: `f₁ = [start, dropl]`, `f₂ = [start, dropr]` -/
noncomputable abbrev f₁ : (C.El × C.El) ⊕ (C.El × (Tour C).El) → (Tour C).El := Sum.elim start fun q => dropl q.1 q.2
noncomputable abbrev f₂ : (C.El × C.El) ⊕ (C.El × (Tour C).El) → (Tour C).El := Sum.elim start fun q => dropr q.1 q.2

variable (tc : C.El × C.El → Int) (cost : (Tour C).El → Int)

/-- tour-defn: `R ≜ cost ≤ cost°` -/
def R : _root_.Rel (Tour C).El (Tour C).El := fun t u => cost t ≤ cost u
/-- `Q ≜ R ∩ next₂ next₂° ∩ head₂ head₂°` (freyd's `Q`) -/
def Q : _root_.Rel (Tour C).El (Tour C).El := fun t u =>
  cost t ≤ cost u ∧ next t.1 = next u.1 ∧ next t.2 = next u.2 ∧ head t.1 = head u.1 ∧ head t.2 = head u.2

/-- B&dM p.215: the cost of `dropl (a, (x, y))` -/
abbrev CostL : Prop := ∀ a t, cost (dropl a t) = cost t + tc (a, next t.1) - tc (head t.1, next t.1) + tc (head t.2, a)
/-- B&dM p.215: the cost of `dropr (a, (x, y))` -/
abbrev CostR : Prop := ∀ a t, cost (dropr a t) = cost t + tc (a, head t.1) - tc (next t.2, head t.2) + tc (next t.2, a)

/-- `dropl` keeps `Q`: both cost deltas are the same number, and the heads and second cities are fixed by `Q` -/
theorem droplQ (hl : CostL tc cost) (a : C.El) (u u' : (Tour C).El) (hq : Q cost u u') :
    Q cost (dropl a u) (dropl a u') := by
  obtain ⟨hc, hn1, hn2, hh1, hh2⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, hl, hn1, hh1, hh2]; omega
  · show next (replaceHead a u.1) = next (replaceHead a u'.1)
    rw [next_replaceHead, next_replaceHead]; exact hn1
  · show next (cons a u.2) = next (cons a u'.2)
    rw [next_cons, next_cons]; exact hh2
  · show head (replaceHead a u.1) = head (replaceHead a u'.1)
    rw [head_replaceHead, head_replaceHead]
  · show head (cons a u.2) = head (cons a u'.2)
    rw [head_cons, head_cons]

/-- `dropr` keeps `Q` -/
theorem droprQ (hr : CostR tc cost) (a : C.El) (u u' : (Tour C).El) (hq : Q cost u u') :
    Q cost (dropr a u) (dropr a u') := by
  obtain ⟨hc, hn1, hn2, hh1, hh2⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, hr, hn2, hh1, hh2]; omega
  · show next (cons a u.1) = next (cons a u'.1)
    rw [next_cons, next_cons]; exact hh1
  · show next (replaceHead a u.2) = next (replaceHead a u'.2)
    rw [next_replaceHead, next_replaceHead]; exact hn2
  · show head (cons a u.1) = head (cons a u'.1)
    rw [head_cons, head_cons]
  · show head (replaceHead a u.2) = head (replaceHead a u'.2)
    rw [head_replaceHead, head_replaceHead]

/-- tour-mono, the `dropl` row at `Q`: `F(Q) [start, dropl] ⊑ [start, dropl] Q` -/
theorem monoL (hl : CostL tc cost) :
    (JF C).relator.map (Q cost) ≫ (Core.Rel.graph f₁ ≫ 𝟙) ≤ (Core.Rel.graph f₁ ≫ 𝟙) ≫ Q cost := by
  rintro s m ⟨t, hst, y, hy, rfl⟩
  subst hy
  rcases s with p | ⟨a, u⟩ <;> rcases t with p' | ⟨b, u'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, ⟨_, rfl, rfl⟩, le_rfl, rfl, rfl, rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    exact ⟨dropl a u, ⟨_, rfl, rfl⟩, droplQ tc cost hl a u u' hq⟩

/-- tour-mono, the `dropr` row at `Q`: `F(Q) [start, dropr] ⊑ [start, dropr] Q` -/
theorem monoR (hr : CostR tc cost) :
    (JF C).relator.map (Q cost) ≫ (Core.Rel.graph f₂ ≫ 𝟙) ≤ (Core.Rel.graph f₂ ≫ 𝟙) ≫ Q cost := by
  rintro s m ⟨t, hst, y, hy, rfl⟩
  subst hy
  rcases s with p | ⟨a, u⟩ <;> rcases t with p' | ⟨b, u'⟩ <;>
    simp only [Lang.PF.relator, Core.BiRelator.comp, Core.BiRelator.sum, Core.BiRelator.prod, Core.Relator.const,
      Core.Relator.idR] at hst
  · obtain rfl : p = p' := Sum.liftRel_inl_inl.1 hst
    exact ⟨_, ⟨_, rfl, rfl⟩, le_rfl, rfl, rfl, rfl, rfl⟩
  · exact (Sum.not_liftRel_inl_inr hst).elim
  · exact (Sum.not_liftRel_inr_inl hst).elim
  · obtain ⟨ha, hq⟩ := Sum.liftRel_inr_inr.1 hst
    obtain rfl : a = b := ha
    exact ⟨dropr a u, ⟨_, rfl, rfl⟩, droprQ tc cost hr a u u' hq⟩

/-- The data of Theorem 8.2 at the tours (companion tour-laws, B&dM p.215): `f₁ = [start, dropl]`,
    `f₂ = [start, dropr]`, `p₁ = p₂ = 𝟙`, sorted by `⊤` (`merge ⊤ = cat`), thinned by `Q`, minimised by `R`. -/
noncomputable def tourThin (hl : CostL tc cost) (hr : CostR tc cost) : Core.BinThin (JF C).relator (Tour C).El where
  f₁ := f₁
  f₂ := f₂
  p₁ := 𝟙
  p₂ := 𝟙
  le := ⊤
  Q := Q cost
  R := R cost
  hp₁ := le_rfl
  hp₂ := le_rfl
  Q_refl := by rintro p _ rfl; exact ⟨le_rfl, rfl, rfl, rfl, rfl⟩
  Q_trans := by
    rintro p r ⟨q, ⟨h1, a1, a2, a3, a4⟩, h2, b1, b2, b3, b4⟩
    exact ⟨h1.trans h2, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  Q_le_R := fun _ _ h => h.1
  R_trans := by rintro p r ⟨q, h1, h2⟩; exact le_trans h1 h2
  mono₁ := monoL tc cost hl
  mono₂ := monoR tc cost hr
  le_refl := le_top
  le_trans := le_top
  le_conn := le_sup_left
  ord₁ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩
  ord₂ := fun s t _ => ⟨_, rfl, _, trivial, rfl⟩

/-- the journeys' initial algebra -/
noncomputable abbrev I (C : Obj) := Lang.PF.initial (JF C)

/-- tour-defn: the specification step `[start, dropl ∪ dropr]` -/
noncomputable def spec : _root_.Rel ((C.El × C.El) ⊕ (C.El × (Tour C).El)) (Tour C).El :=
  Core.Rel.graph f₁ ⊔ Core.Rel.graph f₂

/-- the book's thinned step `cpL ⟨list f₁, list f₂⟩ merge(⊤) thinL(Q)` at `tourThin` -/
noncomputable def step (hl : CostL tc cost) (hr : CostR tc cost) :
    _root_.Rel ((C.El × C.El) ⊕ (C.El × (Tour C).L.El)) (Tour C).L.El :=
  (Lang.listPlusCp (C.prod C) C).cpL ≫ Core.Rel.rpair (Core.listRelator.map (Core.Rel.graph (tourThin tc cost hl hr).f₁) ≫
      Core.Sorting.spec.filter (tourThin tc cost hl hr).p₁)
    (Core.listRelator.map (Core.Rel.graph (tourThin tc cost hl hr).f₂) ≫
      Core.Sorting.spec.filter (tourThin tc cost hl hr).p₂) ≫
    Core.Sorting.spec.merge (tourThin tc cost hl hr).le ≫ Core.Sorting.spec.thinL (tourThin tc cost hl hr).Q

/-- companion tour-laws (§8.6, B&dM p.215): the fold that thins the candidate tours at each city by `Q`, then
    `setify est(R)`, refines `Λ⦇[start, dropl ∪ dropr]⦈ est(R)`: Theorem 8.2 (`thinningFold`) at `PF.initial` of
    `F(X) = (C × C) + C × X` with `listPlusCp (C × C) C`. `hd`: a journey has finitely many tours. -/
theorem tourLaws (hl : CostL tc cost) (hr : CostR tc cost)
    (hd : dom (Λ ((I C).fold spec : Journey C ⟶ Tour C)) = 𝟙) :
    ((I C).fold (step tc cost hl hr) ≫ setify ≫ est (R cost) : Journey C ⟶ Tour C) ≤
      Λ ((I C).fold spec : Journey C ⟶ Tour C) ≫ est (R cost) :=
  calc ((I C).fold (step tc cost hl hr) ≫ setify ≫ est (R cost) : Journey C ⟶ Tour C)
      = 𝟙 ≫ (I C).fold (step tc cost hl hr) ≫ setify ≫ est (R cost) := Relation.eq_comp.symm
    _ ≤ Λ ((I C).fold spec : Journey C ⟶ Tour C) ≫ est (R cost) :=
      thinningFold (X := Journey C) (A := Tour C) (I C) (Lang.listPlusCp (C.prod C) C) (tourThin tc cost hl hr) 𝟙
        _ _ _ _ rfl rfl (by simp only [spec, tourThin, Relation.comp_eq]; rfl)
        (le_of_eq (by rw [Core.Relator.map_id, Relation.comp_eq])) (by rw [Relation.eq_comp]; exact le_rfl) hd

end Rel.Programs.Bitonic
